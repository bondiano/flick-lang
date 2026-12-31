//! Maps the file of a prepared Flick VM image for reading, so that code which no
//! run calls stays in the file and takes no memory of the process.
//!
//! Another program can change a file while it is mapped. A mapping therefore
//! wants a file that nobody may write, never gives a reference to its bytes and
//! copies what is asked for. Who needs the bytes to be the same as before
//! compares the copy. A file that lost its end is an error, unless it does so
//! between the check and the copy: then the system stops the process.

mod mapped;

pub use mapped::MappedFile;
