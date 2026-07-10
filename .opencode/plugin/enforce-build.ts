import type { Plugin } from "@opencode-ai/plugin"

export default (async ({ client, project }) => {
  let lastBuildTime = 0
  let hasEditedSinceBuild = false

  return {
    "tool.execute.before": async (input, output) => {
      // Track .lean edits
      if (input.tool === "edit" && input.params?.filePath?.endsWith?.(".lean")) {
        hasEditedSinceBuild = true
      }
      // Track builds
      if (input.tool === "bash") {
        const cmd = input.params?.command ?? ""
        if (typeof cmd === "string" && cmd.includes("lake build")) {
          // Let the build run, then mark as built (in .after)
        }
      }
    },
    "tool.execute.after": async (input, output) => {
      if (input.tool === "bash") {
        const cmd = input.params?.command ?? ""
        if (typeof cmd === "string" && cmd.includes("lake build")) {
          lastBuildTime = Date.now()
          hasEditedSinceBuild = false
        }
      }
      // Warn (but don't block) if writing a .lean file without building since last edit
      if (input.tool === "edit" && input.params?.filePath?.endsWith?.(".lean") && hasEditedSinceBuild) {
        // Can't block, but the system prompt should handle it
      }
    },
  }
}) satisfies Plugin
