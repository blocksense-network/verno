fn main(x: u32) {
    let v = @[x; 3];
    assert(v.len() == 3);
}
