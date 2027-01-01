//! Keep generated evidence in a new directory, away from the reference tables.
use std::{env, fs, io};

/// Select a fresh output directory. Reject absent or extra arguments.
pub fn destination() -> io::Result<()> {
    let mut args = env::args_os().skip(1);
    let (Some(dir), None) = (args.next(), args.next()) else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "give one unused directory",
        ));
    };
    fs::create_dir(&dir)?;
    env::set_current_dir(dir)
}
