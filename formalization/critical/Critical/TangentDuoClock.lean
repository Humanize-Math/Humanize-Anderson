import Critical.TransitArcScalarStrip

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin LinearFlow Set
set_option maxHeartbeats 790000

variable {N K d e b v R₀ R₁ r t : ℝ}
local notation "H" => Origin.root N

namespace Scalar

variable {tick : ℕ → ℝ} {i j : ℕ} {y δ : ℝ} {B V : ℕ → ℝ → ℝ}


/-- The clock can start at any bounded value. Only a fixed numerical
constant is paid at the endpoint, even for an unnormalised velocity. -/
def startPrice (K : ℝ) : ℝ := 2000000 * K^3 + K^4
def markPrice (K : ℝ) : ℝ := K*K^2*(3*startPrice K)+K*K*K

theorem start_large (h : 1 ≤ K) : 1 ≤ startPrice K := by
  have hk := zero_lt_one.trans_le h
  exact (show 1 ≤ K^4 from one_le_pow₀ h).trans (le_add_of_nonneg_left (by positivity))

theorem start_price (hn : 0 < N) (h : Range K N d e b) (hv : |v| ≤ 2000000/N) :
    |clock N d e b v| ≤ startPrice K := by
  have hd := h.positive
  have hb := h.regular
  have hk := zero_lt_one.trans_le h.large
  have he : clock N d e b v =
      -(N*v)*(1/d)*(1/b/N)^2 - e*(1/d)^2*(1/b/N) := by
    unfold clock LinearFlow.variation
    field_simp
    ring
  have hy : 1/b/N ≤ K := (div_le_iff₀ hn).mpr h.floor
  have hx : |N*v| ≤ 2000000 := by
    rw [abs_mul,abs_of_pos hn]
    exact (le_div_iff₀' hn).mp hv
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_mul (e*(1/d)^2) (1/b/N),abs_mul e ((1/d)^2),abs_of_pos (by positivity : 0 < 1/b/N),
    abs_of_pos (by positivity : 0 < (1/b/N)^2),abs_of_pos (by positivity : 0 < 1/d),
    abs_of_pos (by positivity : 0 < (1/d)^2)]
  have he' := h.slope
  have hi := h.inverse
  exact le_trans (b:=2000000*K*K^2+K*K^2*K) (by gcongr) (le_of_eq (by unfold startPrice; ring))

theorem mark_price (hn : 0 < N) (h : Range K N d e b) (hd' : d ≤ K)
    (hu : N*b ≤ K) (hv : |clock N d e b v| ≤ 3*startPrice K) :
    |v| ≤ markPrice K/N := by
  have hd := h.positive
  have hb := h.regular
  have hk := zero_lt_one.trans_le h.large
  have he : N*v = -d*(N*b)^2*clock N d e b v - e*(1/d)*(N*b) := by
    unfold clock LinearFlow.variation
    field_simp
    ring
  rw [le_div_iff₀' hn,← abs_of_pos hn,← abs_mul,he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos hd,abs_of_pos (by positivity : 0 < (N*b)^2),
    abs_mul (e*(1/d)) (N*b),abs_mul e (1/d),abs_of_pos (by positivity : 0 < 1/d),
    abs_of_pos (by positivity : 0 < N*b)]
  have he' := h.slope
  have hi := h.inverse
  have := zero_lt_one.trans_le (start_large h.large)
  unfold markPrice
  gcongr

theorem mark_terminal (hm : Monotone tick) (hi : r ∈ Icc (tick i) (tick (i+1)))
    (hj : y ∈ Icc (tick j) (tick (j+1))) (hij : i ≤ j) (hr : r ≤ y)
    (hn : Wide N) (hk : 2*K^5 ≤ (H)^2)
    (hr₀ : -3*N ≤ r) (hy : y ≤ 0) (h₀ : |V i r| ≤ 2000000/N)
    (hf : Each tick i j r y (fun n u => Riccati K N d e r (B n) (V n) u))
    (h₁ : jumps tick (value N d e B V) i j ≤ driftScale N 1)
    (hB : N*B j y ≤ K) (hd : d ≤ K) :
    |V j y| ≤ markPrice K/N := by
  let Y := value N d e B V
  have hs : Range K N d e (B i r) := (hf i ⟨le_rfl,hij⟩ _ hi ⟨le_rfl,hr⟩).1
  have he : Range K N d e (B j y) := (hf j ⟨hij,le_rfl⟩ _ hj ⟨hr,le_rfl⟩).1
  have hN := zero_lt_one.trans_le hn.1
  have hl := start_large hs.large
  have ht := zero_lt_one.trans_le hl
  have hb : |Y i r| ≤ startPrice K := start_price hN hs h₀
  refine mark_price hN he hd hB ?_
  have step : |Y j y - Y i r| ≤ N^(-(2*(0:ℝ)))*startPrice K/64 := by
    rw [← Real.norm_eq_abs]
    refine integrate_trace (Y:=Y) (F:=fun n => deriv (Y n)) (M:=fun _ _ => 0)
      (G:=fun _ _ => 0) hm hi hj hij hr hn ht.le (by norm_num : (0:ℝ)<1/200) hr₀ hy ?_ ?_ ?_ ?_
    · rw [Real.norm_eq_abs]; linarith only [hb,ht]
    · intro n hn' u ht' hu
      obtain ⟨h₂,h₃⟩ := (hf n hn' u ht' hu).control hn hk
      refine ⟨h₂,hasDerivAt_const _ _,?_,?_⟩
      · rw [abs_zero]; positivity
      rw [zero_smul,sub_zero]
      refine h₃.trans ?_
      unfold driftRate driftScale
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (add_le_add hl le_rfl) (sq_nonneg _)) (by positivity)
    · exact h₁.trans (div_le_div_of_nonneg_right hl (sq_nonneg _))
    intro T
    simp only [jumps,zero_smul,sub_self,norm_zero,Finset.sum_const_zero]
    unfold driftScale
    positivity

  norm_num at step
  change |Y j y| ≤ _
  linarith only [hb,abs_sub_abs_le_abs_sub (Y j y) (Y i r),step,ht]

end Scalar
end Critical.Tangent.Cubic.Feed


namespace Critical.Shield.Method.Vary.Gauge.EarlyRows
open Tangent Tangent.Origin Set Cubic.Feed
open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
set_option maxHeartbeats 420000
variable {N g b σ l μ H : ℝ} {F T : Bloc →ₗ[ℝ] ℝ} {L : MatrixData}

theorem start_mark (h : EarlyRows N g b F T)
    (hn : Wide N) (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hx : N*g^2 ∈ Icc (2:ℝ) 64) (hf : |F (0,μ,2*g*l,σ • L)| ≤ tangentSize (root N) σ)
    : |T (0,μ,2*g*l,σ • L)/σ| ≤ 2000000/N := by
  have hN := zero_lt_one.trans_le hn.1
  have hg := h.positive
  have ht : 1 ≤ root N := by linarith only [hn.2.1]
  have ht' := zero_lt_one.trans_le ht
  have h₀ : 1 ≤ g * Real.sqrt N := by
    apply (sq_le_sq₀ zero_le_one (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hN.le]
    linarith only [hx.1]
  have h₁ : |l| ≤ 800*σ*g := by
    have hu := origin_slope hl hs
    refine hu.trans ((div_le_iff₀ (Real.sqrt_pos.mpr hN)).mpr ?_)
    rw [mul_assoc (800*σ)]
    exact le_mul_of_one_le_right (by positivity) h₀
  let v := T (0,μ,2*g*l,σ • L)/σ
  let v₀ := 2*g*l/σ
  have hv : |v-v₀| ≤ 1600000/N := by
    refine (h.response ht hs hL h₁ hf).trans ((div_le_self
      (by positivity) (one_le_pow₀ ht)).trans ((le_div_iff₀ hN).mpr ?_))
    linarith only [hx.2]
  have hv₀ : |v₀| ≤ 102400/N := by
    unfold v₀
    rw [abs_div,abs_of_pos hs,abs_mul,abs_of_pos (by positivity : 0 < 2*g)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) hs.le).trans ?_
    rw [div_le_div_iff₀ hs hN]
    linarith only [mul_le_mul_of_nonneg_right hx.2 hs.le]
  have hh := abs_sub_le v v₀ 0
  rw [sub_zero,sub_zero] at hh
  refine (hh.trans (add_le_add hv hv₀)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) hN.le

end Critical.Shield.Method.Vary.Gauge.EarlyRows
