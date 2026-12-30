//! Recover the simultaneous image of the basis in the restricted binary plane.
pub fn partner(east: [u8; 2]) -> Option<[u8; 2]> {
    let [a, c] = east;
    (a < 2 && c < 2).then_some([c, a ^ c])
}

#[cfg(test)]
mod tests {
    use super::partner;
    #[test]
    fn all_four_and_invalid() {
        assert_eq!(partner([0, 0]), Some([0, 0]));
        assert_eq!(partner([1, 0]), Some([0, 1]));
        assert_eq!(partner([0, 1]), Some([1, 1]));
        assert_eq!(partner([1, 1]), Some([1, 0]));
        assert_eq!(partner([0, 2]), None);
        assert_eq!(partner([2, 1]), None);
    }
}
