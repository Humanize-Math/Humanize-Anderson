import Critical.TransitArcScalarBook

noncomputable section
namespace Critical.Tangent.Cubic.Ordered

theorem absorb_area {s : ℝ} (hs : 0 < s) {d : ℕ} (hn : 1 ≤ d) (C : ℝ) :
    (C*s^2)^(2*d-1) = ((s^3)^d * width s d) * C^(2*d-1) := by
  rw [mul_pow,mul_comm (C^_),width,← pow_mul,← pow_mul,← mul_div_assoc,← pow_add]
  congr 1
  rw [eq_div_iff (by positivity : s^2 ≠ 0),← pow_add]
  congr 1
  omega

theorem absorb_plain {s : ℝ} (hs : 0 < s) {d : ℕ} (hn : 1 ≤ d) (C g A : ℝ) :
    (g/s^3)^d * (A * (C*s^2)^(2*d-1)) =
      width s d * (A*C^(2*d-1)*g^d) := by
  rw [absorb_area hs hn,div_pow]
  field_simp
  ring

theorem absorb_mark {s : ℝ} (hs : 0 < s) {d : ℕ} (hn : 1 ≤ d) (C g H A : ℝ) :
    H/s^3 * (g/s^3)^(d-1) * (A * (C*s^2)^(2*d-1)) =
      width s d * (A*C^(2*d-1)*H*g^(d-1)) := by
  rw [absorb_area hs hn,div_pow,div_mul_div_comm,← pow_succ',Nat.sub_add_cancel hn]
  field_simp
  ring

end Critical.Tangent.Cubic.Ordered
