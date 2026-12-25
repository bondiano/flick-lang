/// Native Rust host service intrinsics (`File`, `FileSystem`, `ChildProcess`)
/// shared across all VM tiers via `flick_vm::stdlib::host`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum HostServiceIntrinsic {
    // File (`packages/std/src/File.fl`)
    FileOpen,
    FileClose,
    FileReadHandle,
    FileRead,
    FileWrite,

    // FileSystem (`packages/std/src/FileSystem.fl`)
    FsAccess,
    FsCopy,
    FsCopyFile,
    FsChmod,
    FsChown,
    FsGlob,
    FsExists,
    FsLink,
    FsMakeDirectory,
    FsMakeTempDirectory,
    FsMakeTempDirectoryScoped,
    FsMakeTempFile,
    FsMakeTempFileScoped,
    FsRemoveTemp,
    FsRemoveTempParent,
    FsOpen,
    FsClose,
    FsReadDirectory,
    FsReadFile,
    FsReadFileString,
    FsReadLink,
    FsRealPath,
    FsRemove,
    FsRename,
    FsStat,
    FsSymlink,
    FsTruncate,
    FsUtimes,
    FsWriteFile,
    FsWriteFileString,

    // FileSystem open-file operations
    FsFileStat,
    FsSeek,
    FsSync,
    FsReadAlloc,
    FsFileTruncate,
    FsWrite,
    FsWriteAll,

    // ChildProcess & Host.Process (`packages/process/src/ChildProcess.fl`)
    ProcessMake,
    ProcessSetCwd,
    ProcessSetEnv,
    ProcessPrefix,
    ProcessPipeTo,
    ProcessSetStdin,
    ProcessInheritOutput,
    ProcessSpawn,
    ProcessClose,
    ProcessPid,
    ProcessWait,
    ProcessIsRunning,
    ProcessKill,
    ProcessKillWith,
    ProcessReadStdout,
    ProcessReadStderr,
    ProcessOutputString,
    ProcessOutputLines,

    // Native HTTP server & router (`packages/void-http/src/Http/{Server,Router}.fl`)
    /// Listens with the serve options, the handler and the callback a
    /// request runs; answers the server handle, host and port.
    HttpBind,
    /// Stops a server: `false` while requests the VM took still run within
    /// the grace period, `true` once its sockets and threads are gone.
    HttpClose,
    /// The next request a worker handed to the VM, if any; `None` once the
    /// server is gone.
    HttpAccept,
    HttpRespond,
    HttpRouteMatch,
    /// The handler a server serves now: the one `HttpBind` was given, or the
    /// value a hot swap of that handler's binding put in its place.
    HttpHandler,

    // SQLite connections (`packages/vm-host/src/Vm/Sqlite.fl`)
    /// Opens a connection from a `Vm.Sqlite.Config`.
    SqliteOpen,
    /// Closes a connection; closing twice is a no-op.
    SqliteClose,
    /// Runs a statement with its parameters and answers its rows.
    SqliteQuery,
    /// Runs a statement with its parameters and answers the rows it changed.
    SqliteExecute,

    // VM graphics, window ownership, and input (packages/vm-host).
    GraphicsOpen,
    GraphicsReady,
    GraphicsClose,
    GraphicsInfo,
    GraphicsQueue,
    GraphicsClear,
    GraphicsBufferCreate,
    GraphicsBufferDestroy,
    GraphicsBufferWrite,
    GraphicsBufferCopy,
    GraphicsBufferRead,
    GraphicsTextureCreate,
    GraphicsTextureDestroy,
    GraphicsTextureWrite,
    GraphicsTextureRead,
    GraphicsBufferToTexture,
    GraphicsTextureToBuffer,
    GraphicsTextureViewCreate,
    GraphicsTextureViewDestroy,
    GraphicsSamplerCreate,
    GraphicsSamplerDestroy,
    GraphicsReadbackPoll,
    GraphicsReadbackCancel,
    GraphicsShaderModuleCreate,
    GraphicsShaderModuleDestroy,
    GraphicsBindGroupLayoutCreate,
    GraphicsBindGroupLayoutDestroy,
    GraphicsPipelineLayoutCreate,
    GraphicsPipelineLayoutDestroy,
    GraphicsBindGroupCreate,
    GraphicsBindGroupDestroy,
    GraphicsRenderPipelineCreate,
    GraphicsRenderPipelineDestroy,
    GraphicsQueueSubmit,
    GraphicsSubmissionPoll,
    GraphicsQueueLastSubmission,
    WindowOpen,
    WindowReady,
    WindowClose,
    WindowSurfaceFormat,
    WindowAcquire,
    WindowFinish,
    WindowAbandon,
    InputPoll,
    /// Cooperatively parks the active fiber until the host wake handle
    /// signals readiness (GPU device/readback/submission or window input).
    HostWait,
    /// Cooperatively parks the active fiber until a window finishes opening.
    HostWaitReady,
}

impl HostServiceIntrinsic {
    const fn graphics_arity(self) -> Option<usize> {
        Some(match self {
            Self::GraphicsOpen
            | Self::GraphicsReady
            | Self::GraphicsClose
            | Self::GraphicsInfo
            | Self::GraphicsQueue
            | Self::GraphicsBufferDestroy
            | Self::GraphicsTextureDestroy
            | Self::GraphicsTextureViewDestroy
            | Self::GraphicsSamplerDestroy
            | Self::GraphicsReadbackPoll
            | Self::GraphicsReadbackCancel
            | Self::GraphicsShaderModuleDestroy
            | Self::GraphicsBindGroupLayoutDestroy
            | Self::GraphicsPipelineLayoutDestroy
            | Self::GraphicsBindGroupDestroy
            | Self::GraphicsRenderPipelineDestroy
            | Self::GraphicsSubmissionPoll
            | Self::GraphicsQueueLastSubmission
            | Self::WindowReady
            | Self::WindowClose
            | Self::WindowSurfaceFormat
            | Self::WindowAcquire
            | Self::WindowAbandon
            | Self::InputPoll
            | Self::HostWait
            | Self::HostWaitReady => 1,
            Self::GraphicsClear
            | Self::GraphicsBufferCreate
            | Self::GraphicsTextureCreate
            | Self::GraphicsSamplerCreate
            | Self::GraphicsShaderModuleCreate
            | Self::GraphicsBindGroupLayoutCreate
            | Self::GraphicsPipelineLayoutCreate
            | Self::GraphicsBindGroupCreate
            | Self::GraphicsRenderPipelineCreate
            | Self::GraphicsQueueSubmit
            | Self::WindowOpen
            | Self::WindowFinish => 2,
            Self::GraphicsBufferRead
            | Self::GraphicsTextureRead
            | Self::GraphicsTextureViewCreate => 3,
            Self::GraphicsBufferWrite
            | Self::GraphicsBufferCopy
            | Self::GraphicsTextureWrite
            | Self::GraphicsBufferToTexture
            | Self::GraphicsTextureToBuffer => 4,
            _ => return None,
        })
    }

    pub fn arity(self) -> usize {
        if let Some(n) = self.graphics_arity() {
            return n;
        }
        match self {
            Self::FileOpen
            | Self::FileClose
            | Self::FileReadHandle
            | Self::FileRead
            | Self::FsExists
            | Self::FsMakeTempDirectory
            | Self::FsMakeTempDirectoryScoped
            | Self::FsMakeTempFile
            | Self::FsMakeTempFileScoped
            | Self::FsRemoveTemp
            | Self::FsRemoveTempParent
            | Self::FsClose
            | Self::FsReadFile
            | Self::FsReadFileString
            | Self::FsReadLink
            | Self::FsRealPath
            | Self::FsStat
            | Self::FsFileStat
            | Self::FsSync
            | Self::ProcessInheritOutput
            | Self::ProcessSpawn
            | Self::ProcessClose
            | Self::ProcessPid
            | Self::ProcessWait
            | Self::ProcessIsRunning
            | Self::ProcessKill
            | Self::ProcessReadStdout
            | Self::ProcessReadStderr
            | Self::ProcessOutputString
            | Self::ProcessOutputLines
            | Self::HttpClose
            | Self::HttpAccept
            | Self::HttpHandler
            | Self::SqliteOpen
            | Self::SqliteClose => 1,

            Self::FileWrite
            | Self::FsAccess
            | Self::FsCopyFile
            | Self::FsChmod
            | Self::FsGlob
            | Self::FsLink
            | Self::FsMakeDirectory
            | Self::FsOpen
            | Self::FsReadDirectory
            | Self::FsRemove
            | Self::FsRename
            | Self::FsSymlink
            | Self::FsTruncate
            | Self::FsFileTruncate
            | Self::FsWrite
            | Self::FsWriteAll
            | Self::ProcessMake
            | Self::ProcessSetCwd
            | Self::ProcessSetEnv
            | Self::ProcessPipeTo
            | Self::ProcessSetStdin
            | Self::ProcessKillWith
            | Self::HttpRespond => 2,

            Self::FsCopy
            | Self::FsChown
            | Self::FsUtimes
            | Self::FsWriteFile
            | Self::FsWriteFileString
            | Self::FsSeek
            | Self::FsReadAlloc
            | Self::ProcessPrefix
            | Self::HttpBind
            | Self::SqliteQuery
            | Self::SqliteExecute => 3,

            Self::HttpRouteMatch => 4,
            _ => unreachable!("graphics variants handled above"),
        }
    }
}
