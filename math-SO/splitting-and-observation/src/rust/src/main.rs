//! Stream one request per line. Stop at the first malformed line.
use splitting_and_observation_controls::request;
use std::io::{self, BufRead, Write};
use std::process::ExitCode;

fn process() -> io::Result<()> {
    let mut output = io::BufWriter::new(io::stdout().lock());
    for (i, line) in io::stdin().lock().lines().enumerate() {
        let reply = request(&line?).map_err(|reason| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("Line {}. {reason}", i + 1),
            )
        })?;
        writeln!(output, "{reply}")?;
    }
    output.flush()
}

fn main() -> ExitCode {
    match process() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(2)
        }
    }
}
