# geodist-lab

Mô phỏng chính xác quy mô nhỏ **tập hữu hạn trên đường thẳng mà mọi
khoảng cách nằm trong một cấp số nhân** — hằng số Lenstra hạng một —
theo Michał Przybylski, Leon Przybylski, *Finite sets of reals whose
distances lie in one geometric progression: a rank-one analogue of
Lenstra's constant* ([arXiv:2612.30182](https://arxiv.org/abs/2612.30182),
nộp 18/12/2026). Đã đọc abstract + toàn văn HTML Mục 1–12 (Định lý
A/B, Lemma C về nghiệm chung của tam thức Xⁿ−Xᵐ−1, cấu trúc T(x)
Lemma 4.3, bốn điểm Mệnh đề 5.1–5.2, rút gọn coset Lemma 6.1, trường
hợp plastic Mệnh đề 7.1, Lenstra Mục 9, lưới logarit
Campolina–Mailybaev Mục 10, kiểm chứng số Mục 11).

Với x>1, N(x) là cỡ lớn nhất của tập S⊂ℝ mà mọi khoảng cách
|s−t|∈c·x^ℤ. Bài báo chứng minh N(x)=5 iff x^d=ρ (số plastic,
ρ³=ρ+1), N(x)=4 iff x^d=φ (tỉ lệ vàng), N(x)=3 iff có quan hệ
xⁿ−xᵐ=1 ngoài hai họ trên, còn lại N(x)=2; tập cực trị duy nhất sai
khác t↦b±x^j·t. Lab này cài lại độc lập bằng thư viện chuẩn thuần:
gcd đa thức trên ℚ qua modulo nhiều số nguyên tố + CRT có chứng chỉ
chia chính xác, sàng lọc coprime modulo 2 bằng bitmask, khoảng hữu
tỉ của nghiệm x>1 và lập luận đầy đủ kiểu Mục 11 (chặn
x^M(x−1)>1, x^K>2 khoanh mọi quan hệ vào hình chữ nhật hữu hạn, ứng
viên còn lại quyết bằng gcd + dấu g(1), không bao giờ bằng dung
sai), oracle từ bước (step word) từ tập quan hệ T(x), số học chính
xác trong ℚ(φ) và ℚ(ρ), triad/lưới logarit. Float chỉ dùng ở bảng
defect cuối và ghi rõ là khám phá số.

## Phát hiện chính (số chính xác, quy mô nhỏ)

- **Chứng nhận T(x) và N(x) độc lập khớp tuyệt đối Định lý A,
  tái lập nguyên văn Mục 11 (E3)**: mọi cặp đầu vào 0≤m<n≤60
  (1830 cặp, 1818 cơ số phân biệt) được chứng nhận đầy đủ trong
  ~48 giây — T(x) đúng dạng Lemma 4.3 từng cặp, đếm theo N:
  **1768 cặp N=3, 30 cặp N=4, 32 cặp N=5**; chặn hình chữ nhật
  lớn nhất M=386, K=61 và số mũ quan hệ lớn nhất 100
  (T(ρ^(1/20))={(60,20),(100,80)}), trùng từng số bài báo công
  bố bằng C++/GMP + Lean. Sàng lọc khoảng dùng Decimal làm tròn
  có hướng (floor/ceiling) nên mọi loại trừ đều nghiêm ngặt; ứng
  viên sót lại quyết bằng gcd chính xác + dấu g(1).
- **Census gcd hai tam thức tái lập nguyên văn Mục 11 (E1)**:
  1≤m<n≤60 có 1770 tam thức, 1.565.565 cặp; chỉ **5345 cặp
  (0,34%) có gcd không hằng**, và đúng **12 cặp có nghiệm chung
  >1**, chính là {(3d,d),(5d,4d)} d=1..12 — Lemma C ở quy mô
  này, ~77 giây. Phần lớn gcd không hằng là bậc 2 (4943/5345,
  phần cyclotomic kiểu Φ₆(X^d)); bậc 4 có 300, bậc 6 có 67, các
  bậc còn lại thưa dần tới 36 (gcd plastic d=12). Sàng lọc mod 2
  bằng bitmask loại gần hết cặp coprime trước khi gcd chính xác
  modulo nhiều số nguyên tố + CRT.
- **Mảnh chứng minh Lemma C kiểm từng bước**: hệ số Xⁿ của
  f·f̃ bằng đúng 3 mọi 1≤m<n≤14 (eq. (3), nền của Lemma 3.1);
  Φ₆|Xᵃ−Xᵇ−1 với gcd(a,b)=1 iff (a,b)≡(1,2) hoặc (5,4) mod 6,
  kiểm toàn bộ a≤60 (ghi chú sau Lemma 3.4); phương trình đa tập
  Bước 5 {a,b+1,1,e}={a+1,b+2,b,2} có nghiệm duy nhất (a,b,e)=
  (3,1,4) tới a≤300; phân tích X⁵−X⁴−1=Φ₆·(X³−X−1) nguyên văn;
  Nhận xét 3.6: X⁵⁰−X⁴−1 chia hết cho X⁴−X²+1 chứ không phải
  X⁴+X²+1 (dấu của Ljunggren). Cặp có m=0 (Xⁿ−2) không bao giờ
  chia nghiệm với tam thức m>0, kiểm n,b≤12 bằng gcd.
- **Từ bước cực trị duy nhất đúng Định lý B**: oracle từ tập quan
  hệ cho plastic d=1 đúng hai từ 5 điểm (−4,1,1) và (−1,−1,4)
  (ảnh phản chiếu của nhau), 5 từ 4 điểm của bảng (7), 0 từ 6
  điểm; vàng đúng một từ (−1,1) tự phản chiếu; quan hệ đơn
  (n,m) với n≠2m không bao giờ qua 3 điểm (Mệnh đề 5.2, kiểm mọi
  n≤20), và mẫu P1=(m,m) chỉ sống khi n=3m — tức đúng lúc quan hệ
  thứ hai plastic xuất hiện và giả thiết "quan hệ đơn" sụp. Họ
  plastic d=2,5 cho từ cực trị co giãn đúng (−4d,d,d)/(−d,−d,4d)
  nhờ rút gọn coset.
- **Tập cực trị chính xác trong ℚ(φ), ℚ(ρ)**: số mũ khoảng cách
  của E_φ={0,1,φ,φ²} là {−1,0,0,1,1,2} (một đẳng thức 1+φ=φ² dùng
  bốn lần, Nhận xét 5.4); E_ρ={0,1,ρ,ρ²,ρ³} cho
  {−4,−3,−2,−1,0,0,1,1,2,3}, E′_ρ={0,1,ρ²,ρ³,ρ⁵} cho
  {−2,−1,0,1,2,2,3,3,4,5}, và ρ⁵−ρ²E_ρ=E′_ρ nguyên văn — phản
  chiếu thật sự cần cho họ plastic, không cần cho họ vàng
  (φ²−E_φ=E_φ). Chặn trường thặng dư Nhận xét 9.5 kiểm lại:
  X²+X+1 bất khả quy trên F₂ nên |S|≤4 trong ℤ[φ]; (5,ρ−2) có
  chuẩn 5 vì 2³−2−1≡0 mod 5.
- **Lưới logarit Campolina–Mailybaev**: triad có thứ tự tại 1
  đếm đúng 12 (plastic), 6 (một quan hệ m>0), 3 (λ=2); đồ thị
  triad liên thông iff g=gcd mọi thành phần của T(λ) bằng 1
  (Lemma 10.3) trên cửa sổ số mũ hữu hạn, kể cả họ co giãn d=2
  tách thành d thành phần. Đếm lại vùng cổ điển: 1191 cặp nguyên
  tố cùng nhau 1≤a<b≤62, đúng **199** cặp có λ≥1,05 (dấu chính
  xác tại 21/20), gồm (1,3) và (4,5) — khớp Mục 10; tỉ lệ
  λ≥1,05 tụt từ 100% (b≤10) xuống 16,7% (b≤62), và số đếm
  **bão hoà đúng 199** tới b≤100: λ≥1,05 ép
  1=λᵃ(λ^(b−a)−1)≥1,05^(b−1)·0,05 nên b≤62 là chặn cứng
  (1,05⁶²·0,05≈1,030>1), ràng buộc cổ điển chỉ chạm hữu hạn cặp. Ngưỡng dưới 1,05 chính xác: ρ^(1/d)<1,05 từ d=6,
  φ^(1/d) từ d=10, 2^(1/d) từ d=15.
- **Cơ số hữu tỉ gần như luôn N=2**: T(p/q) đầy đủ bằng cùng lập
  luận chặn M,K cho x=3/2,4/3,5/4,6/5,7/5,11/10 đều rỗng; chỉ
  x=2 có quan hệ (1,0) và N=3 ({0,1,2}, không phải đơn vị —
  Mệnh đề 9.1 không áp dụng, đúng như bài báo lưu ý).
- **Bẫy dung sai và defect (khám phá số, float)**: tại
  x=2+10⁻ᵏ, x−1−1=10⁻ᵏ chính xác nhưng float(x)=2,0 từ k≥16 —
  kiểm tra thành viên bằng dung sai sẽ nhận quan hệ giả, đúng
  cảnh báo Mục 11. Defect (khoảng cách log_x của khoảng cách tới
  ℤ gần nhất, tìm trên mẫu số mũ khe bị chặn) bằng 0 đúng tại cỡ
  N(x) cho φ/ρ và ≥0,087 tại cỡ N(x)+1 trong cửa sổ tìm kiếm;
  nhưng defect **không tăng đơn điệu** theo cỡ: thêm một điểm
  gần trùng (khe rất nhỏ so đường kính) giữ nguyên defect, nên
  defect log-scale một mình không đo được độ gần cực trị nếu
  không chặn tỉ lệ khe/đường kính.

## Chạy

```bash
python3 -m unittest discover -s tests   # 28 test
python3 benchmarks/bench_geodist.py      # 15 bảng
```

Thư viện chuẩn thuần, Python ≥3.10. Benchmark 15 bảng (chứng nhận
n≤20, census gcd n≤40, đếm Campolina–Mailybaev tới b≤100) chạy
dưới nửa phút; chứng nhận đầy đủ n≤60 ~48 giây và census gcd
n≤60 ~77 giây bằng cùng hàm thư viện.

## Giới hạn

- Chứng nhận T(x) và census gcd đã chạy tới n≤60 như bài báo,
  nhưng bằng Python thư viện chuẩn thay C++/GMP + Lean; phần hình
  thức hoá Lean của bài báo không được tái lập.
- Oracle từ bước quyết định N(x) từ T(x) đã chứng nhận; nó không
  tự chứng minh Lemma C — phần đó được kiểm ở quy mô hữu hạn qua
  census gcd và các mảnh Bước 5/Φ₆ ở trên.
- Bảng defect là float, cửa sổ mẫu số mũ khe bị chặn
  (−4..4 sau chuẩn hoá khe đầu), chỉ để khám phá.

## English summary

Exact small-case laboratory for geometric-progression distance sets
and the rank-one Lenstra constant (arXiv:2612.30182): modular/CRT
polynomial gcd with certified exact division, mod-2 coprimality
screening, rational root enclosures plus the Section 11
completeness bounds to certify the full relation set T(x) and N(x)
for every input trinomial with n≤60 (matching Theorem A pair by
pair), a gcd census of trinomial pairs (only the plastic pairs
{(3d,d),(5d,4d)} share a root >1), step-word oracle reproducing
the extremal words and the role of reflection, exact extremal sets
in Q(φ) and Q(ρ), triad/logarithmic-lattice checks including the
1191/199 Campolina–Mailybaev counts, and a float defect exploration
with its near-duplicate plateau caveat. Pure standard library.
