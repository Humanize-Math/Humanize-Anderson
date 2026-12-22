import Critical.RingsRows
import Critical.JointActivity

noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance transitPackingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

open Method
open scoped ContinuousMap
variable {β N L K τ : ℝ} {g : Setup β}
    (m : Method g) (i : Cutoff) (b : Mesh g N (micro L B i))
    (hn : 0 < (⌊i.length⌋₊:ℝ)) {J p k : ℕ}

def EndWidth (g : Setup β) (J p : ℕ) (K N : ℝ) : Prop :=
  ∃ α P : ℝ, 0 < α ∧ 0 ≤ P ∧ 8*P ≤ N ∧
    (Ladder.power (2*J):ℝ)+2 ≤ p*α ∧ 2 ≤ N ∧
    ∀ x : ℝ, N ≤ x → Power g.M (2*|g.loss.K|) (2*K) (5*g.δ) P α ⌊x⌋₊

theorem end_widths (g : Setup β) (J : ℕ) (hK : 0 ≤ K) :
    ∃ p : ℕ, ∀ᶠ N in atTop, EndWidth g J p K N := by
  obtain ⟨α,P,hα,hP,h⟩ := power g.nonneg (by positivity : 0 ≤ 2*|g.loss.K|)
    (by positivity : 0 ≤ 2*K) (mul_pos (by norm_num : (0:ℝ) < 5) g.pos)
  obtain ⟨p,hp⟩ := enough J hα
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨p,?_⟩
  filter_upwards [eventually_ge_atTop (8*P),eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (T+1)] with N hu hv hw
  exact ⟨α,P,hα,hP,hu,hp,hv,fun x hx => hT _ (by linarith only [hw,hx,Nat.lt_floor_add_one x])⟩


/-- Sparse energy at every scale well below the terminal radius.
The terminal solution uses the isotropic measurement cap. -/
theorem end_sparse (F G : ℕ → C(UnitTorus,ℝ))
    (h : EndWidth g J p K N) (hi : N ≤ i.length) (hk : k < b.k)
    (hf : uncrowded b F (i.length^(packingPower J p+1)) K)
    (hg : uncrowded b G (i.length^(packingPower J p+1)) K)
    (d : Layered A g.M ⌊i.length⌋₊ b.k)
    (hpre : ∀ {τ : ℝ}, 0 < τ → τ ≤ b.t b.k → Screen.Lower Screen.iso (Screen.form A) τ (5*g.δ))
    (v : Alarm.Stage Screen.iso A (b.t b.k) (5*g.δ))
    (hlt : (i.length^packingPower J p)^2 * b.t (k+1) ≤ b.t b.k) :
    charge F G k (smoothAt b hn k (v.R zeroMode)) ≤
      Ladder.leakage N (2*J)/4 * (b.t b.k / (5*g.δ))^2 := by
  obtain ⟨α,P,hα,hP,h₀,hp,hN,hpower⟩ := h
  have hn' : 0 < N := by linarith only [hN]
  have hL := hN.trans hi
  have hL' := i.length_pos
  have hstep : (b.k:ℝ) ≤ 2*|g.loss.K| *(⌊i.length⌋₊:ℝ) := by
    have hh : N ≤ 2*(⌊i.length⌋₊:ℝ) := by linarith only [hi,hN,Nat.lt_floor_add_one i.length]
    exact b.count.trans
      ((mul_le_mul (le_abs_self _) hh hn'.le (abs_nonneg _)).trans_eq (by ring))
  have ht : b.t b.k ≤ 1 := (b.last _ le_rfl).trans
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) g.beta.le) hn'.le))
  let w := Real.sqrt (b.t (k+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (b.pos _)
  let D := i.length^packingPower J p
  have hD : 2 ≤ D := (radius J p hL).1
  have hr : D*w ≤ Real.sqrt (b.t b.k) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (b.pos _).le]
    exact hlt
  have hu := (radius J p hL).2
  have hs : k+1 < b.k := by
    by_contra! h
    have hi' : D*w ≤ w := by simpa only [le_antisymm h hk] using hr
    linarith only [hi',mul_le_mul_of_nonneg_right hD hw.le,hw]
  obtain ⟨a',ha⟩ := Patch.from_counts i b F G k
    (show D*w < (D+1)*w by linarith only [hw])
    (uncrowded.local b F hf hu hs) (uncrowded.local b G hg hu hs)
  refine (a'.smoothed i b hn F G k ha (v.R zeroMode)).trans ?_
  refine (hpower i.length hi hstep ht (by positivity : 0 < 2*w)
    (mul_le_mul_of_nonneg_right hD hw.le) hr d hpre v a' zeroMode zeroMode_unit.le).trans ?_
  rw [mul_right_comm _ _ ((_ / _) ^ α)]
  exact mul_le_mul_of_nonneg_right (budget hL hP (h₀.trans hi)
    (Nat.floor_le hL'.le) hn' hi hw hα hp) (sq_nonneg _)

end Critical.Shield.Rings
