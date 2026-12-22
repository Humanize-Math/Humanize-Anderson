import FixedMass.Parameters
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! The terminal parameter, including all choices of error at fixed u. -/
noncomputable section
open Filter Topology FixedMass
namespace Critical

structure Cutoff where
  ε : ℝ
  strength : ℝ
  positive : 0 < ε
  small : ε < 1
  coupling_pos : 0 < strength

namespace Cutoff
def length (i : Cutoff) := logCutoff i.ε
def y (i : Cutoff) := 2 * Real.pi ^ 2 * i.length / i.strength ^ 2
def width (i : Cutoff) := i.length ^ (-(1/4) : ℝ)
def error (u : ℝ) (i : Cutoff) :=
  i.y - (i.length + 21/32 * Real.log i.length + u)
def approach (u : ℝ) := comap (fun i : Cutoff => (i.ε, error u i)) (𝓝 (0,0))

theorem length_pos (i : Cutoff) : 0 < i.length :=
  Real.log_pos ((lt_div_iff₀ i.positive).mpr (by simpa using i.small))

theorem width_pos (i : Cutoff) : 0 < i.width :=
  Real.rpow_pos_of_pos i.length_pos _

theorem normalized (i : Cutoff) (c b : ℝ) :
    (c-b) / i.width = i.length ^ (1/4 : ℝ) * (c-b) := by
  rw [width, Real.rpow_neg i.length_pos.le, div_inv_eq_mul, mul_comm]

theorem tendsto_iff {J : Type*} {l : Filter J} {i : J → Cutoff} {u : ℝ} :
    Tendsto i l (approach u) ↔
      Tendsto (fun j => (i j).ε) l (𝓝 0) ∧ Tendsto (fun j => error u (i j)) l (𝓝 0) := by
  rw [approach, tendsto_comap_iff]
  constructor
  · intro h
    exact ⟨(continuous_fst.tendsto ((0,0) : ℝ × ℝ)).comp h,
      (continuous_snd.tendsto ((0,0) : ℝ × ℝ)).comp h⟩
  · exact fun h => h.1.prodMk_nhds h.2

theorem length_tendsto {u : ℝ} : Tendsto length (approach u) atTop := by
  have he := (tendsto_iff.mp (show Tendsto id (approach u) (approach u) from tendsto_id)).1
  have he' : Tendsto Cutoff.ε (approach u) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨he, Eventually.of_forall Cutoff.positive⟩
  change Tendsto (fun i : Cutoff => Real.log (1 / i.ε)) (approach u) atTop
  simpa only [one_div, Function.comp_def] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp he')

theorem width_tendsto {u : ℝ} : Tendsto width (approach u) (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp length_tendsto

/-- Reciprocal tuning with error exactly zero. -/
def tuned (u F : ℝ) :=
  lambdaCritical * Real.sqrt (F / (F + 21/32 * Real.log F + u))

theorem tuned_sq {u F : ℝ} (hF : 0 < F) (hy : 0 < F + 21/32 * Real.log F + u) :
    tuned u F ^ 2 = 2 * Real.pi ^ 2 * F / (F + 21/32 * Real.log F + u) := by
  rw [tuned, mul_pow, lambdaCritical_sq, Real.sq_sqrt (div_pos hF hy).le, mul_div_assoc]

/-- Gives a common reference sequence at each u without assuming that
any comparison subsequence or limiting law already exists. -/
theorem exists_sequence (u : ℝ) : ∃ i : ℕ → Cutoff, Tendsto i atTop (approach u) := by
  let L : ℕ → ℝ := fun n => (n : ℝ) + (|u| + 1)
  have hL (n : ℕ) : 1 ≤ L n := by
    unfold L
    linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg u]
  have hpos (n : ℕ) : 0 < L n := zero_lt_one.trans_le (hL n)
  have hy (n : ℕ) : 0 < L n + 21/32 * Real.log (L n) + u := by
    have hlog := Real.log_nonneg (hL n)
    have hbase : 0 < L n + u := by
      unfold L
      linarith [Nat.cast_nonneg (α := ℝ) n, neg_le_abs u]
    rw [add_right_comm]
    exact add_pos_of_pos_of_nonneg hbase (mul_nonneg (by norm_num) hlog)
  let i : ℕ → Cutoff := fun n =>
    ⟨Real.exp (-L n), tuned u (L n), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hpos n)),
      mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos)
        (Real.sqrt_pos.mpr (div_pos (hpos n) (hy n)))⟩
  refine ⟨i, tendsto_iff.mpr ⟨?_,?_⟩⟩
  · have hl : Tendsto L atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hl)
  · have he (n : ℕ) : error u (i n) = 0 := by
      have hlen : (i n).length = L n := by
        simp only [length, logCutoff, i, one_div, Real.log_inv, Real.log_exp, neg_neg]
      unfold error y
      rw [hlen, show (i n).strength = tuned u (L n) from rfl, tuned_sq (hpos n) (hy n)]
      have hp := Real.pi_pos
      have h := hpos n
      have h' := hy n
      field_simp
      ring
    simp_rw [he]
    exact tendsto_const_nhds
end Cutoff
end Critical
