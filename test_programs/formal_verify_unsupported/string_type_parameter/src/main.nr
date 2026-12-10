fn main(s: str<5>, x: u32) {
    assert(id(s) == s);
    assert(x == x);
}

fn id(s: str<5>) -> str<5> {
    s
}
