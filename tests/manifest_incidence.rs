use nietslov::goal::{self, Answer};

const LIST: [u32; 12] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14];

/// Three of what is left, and the rest.
fn threes(left: u32) -> impl Iterator<Item = (u32, u32)> {
    (0..1u32 << 12)
        .filter(move |s| s & !left == 0 && s.count_ones() == 3)
        .map(move |s| (s, left & !s))
}
fn sum(s: u32) -> u32 {
    (0..12).filter(|i| s >> i & 1 == 1).map(|i| LIST[i]).sum()
}

#[test]
fn common_total_needs_a_connected_equality_graph() {
    let head = "Space draw a,b,c,d,e,f,g,h,j,k,l,m from [1,2,3,4,5,6,7,8,9,10,11,14];";
    let ask = |rows: &str| {
        let d = goal::discover(&format!("{head} {rows}; count"), 1_000_000);
        let c = d.certificate.unwrap();
        assert!(c.verify());
        let Answer::Count { count } = c.answer else {
            panic!("missing count");
        };
        count.parse::<u32>().unwrap()
    };
    // Split the numbers into four ordered threes by hand. Each three can be
    // arranged in six ways.
    let (mut all, mut two, mut twice, mut ordered) = (0, 0, 0, 0);
    for (a, left) in threes((1 << 12) - 1) {
        for (d, left) in threes(left).filter(|x| sum(x.0) == sum(a)) {
            for (g, k) in threes(left).filter(|x| sum(x.0) == sum(x.1)) {
                let n = 6u32.pow(4);
                two += n;
                all += if sum(g) == sum(a) { n } else { 0 };
                ordered += if sum(g) >= sum(d) { n } else { 0 };
                // One more row reads h twice: j+h+h=d+e+f.
                let at: Vec<u32> = (0..12)
                    .filter(|i| g >> i & 1 == 1)
                    .map(|i| LIST[i])
                    .collect();
                let pairs = at.iter().flat_map(|h| at.iter().map(move |j| (h, j)));
                let hits = pairs.filter(|(h, j)| h != j && *j + 2 * *h == sum(d));
                twice += 6u32.pow(3) * hits.count() as u32;
                assert_eq!(sum(g), sum(k));
            }
        }
    }
    assert!(all > 0);
    assert_eq!(ask("let t=a+b+c; where d+e+f=t & g+h+j=t & k+l+m=t"), all);
    assert_eq!(ask("where d+e+f=a+b+c & m+l+k=g+h+j & j+h+g=d+f+e"), all);
    let open = "where a+b+c=d+e+f & g+h+j=k+l+m";
    assert_eq!(ask(open), two);
    assert_eq!(ask(&format!("{open} & j+h+h=d+e+f")), twice);
    assert_eq!(ask(&format!("{open} & j+h+g>=d+e+f")), ordered);
}
