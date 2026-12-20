export const targets = [
  { id: 'darwin-arm64', triple: 'aarch64-macos', format: 'macho', magic: 'cffaedfe' },
  { id: 'darwin-x64', triple: 'x86_64-macos', format: 'macho', magic: 'cffaedfe' },
  { id: 'linux-arm64', triple: 'aarch64-linux-gnu.2.34', format: 'elf', magic: '7f454c46' },
  { id: 'linux-x64', triple: 'x86_64-linux-gnu.2.34', format: 'elf', magic: '7f454c46' },
  { id: 'win32-x64', triple: 'x86_64-windows-gnu', format: 'pe', magic: '4d5a' },
] as const
