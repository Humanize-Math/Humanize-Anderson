import Critical.RingsWindow
import Critical.RingsPower

/-! The two histories may be completely dependent. A same-level packing
bound for each history suffices for all compressed probe optimizers on
either of the two physical prefixes. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsSparseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

open Method
open scoped ContinuousMap
variable {β N L K τ : ℝ} {g : Setup β}
    (m : Method g) (i : Cutoff) (b : Mesh g N (micro L B i))
    (hn : 0 < (⌊i.length⌋₊:ℝ)) {J p k : ℕ}

def Width (g : Setup β) (J p : ℕ) (K N : ℝ) : Prop :=
  ∃ α P : ℝ, 0 < α ∧ 0 ≤ P ∧ 8*P ≤ N ∧
    (Ladder.power (2*J):ℝ)+2 ≤ p*α ∧ 2 ≤ N ∧
    ∀ x : ℝ, N ≤ x → Power g.M (2*|g.loss.K|) (2*K) (10*g.δ) P α ⌊x⌋₊

theorem widths (g : Setup β) (J : ℕ) (hK : 0 ≤ K) :
    ∃ p : ℕ, ∀ᶠ N in atTop, Width g J p K N := by
  obtain ⟨α,P,hα,hP,h⟩ := power g.nonneg (by positivity : 0 ≤ 2*|g.loss.K|)
    (by positivity : 0 ≤ 2*K) (mul_pos (by norm_num : (0:ℝ) < 10) g.pos)
  obtain ⟨p,hp⟩ := enough J hα
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨p,?_⟩
  filter_upwards [eventually_ge_atTop (8*P),eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (T+1)] with N hu hv hw
  exact ⟨α,P,hα,hP,hu,hp,hv,fun x hx => hT _ (by linarith only [hw,hx,Nat.lt_floor_add_one x])⟩

theorem sparse (a : RealAxis.HeatSymbol) (F G : ℕ → C(UnitTorus,ℝ))
    (norms : ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ j y, ‖(m.probes w).p j y‖ ≤ 1)
    (h : Width g J p K N) (hi : N ≤ i.length) (hk : k < b.k)
    (hf : uncrowded b F (i.length^(packingPower J p+1)) K)
    (hg : uncrowded b G (i.length^(packingPower J p+1)) K)
    (d : Layered A g.M ⌊i.length⌋₊ k)
    (hpre : ∀ {τ : ℝ}, 0 < τ → τ ≤ b.t (k+1) → Screen.Lower a (Screen.form A) τ (10*g.δ))
    (v : Alarm.Stage a A (b.t (k+1)) (10*g.δ)) {ε : ℝ} (he : 0 ≤ ε)
    (he' : 10*g.δ*ε ≤ Ladder.leakage N (2*J)/4)
    (hc : m.fullCompression i b (n := (⌊i.length⌋₊:ℝ)) a ε k A) :
    m.sparseProbes i b hn a F G (spread i J p) (Ladder.leakage N (2*J)) k A := by
  obtain ⟨α,P,hα,hP,h₀,hp,hN,hpower⟩ := h
  have hn' : 0 < N := by linarith only [hN]
  have hL := hN.trans hi
  have hL' := i.length_pos
  have hd := mul_pos (by norm_num : (0:ℝ) < 10) g.pos
  have hstep : (k:ℝ) ≤ 2*|g.loss.K| *(⌊i.length⌋₊:ℝ) := by
    have hh : N ≤ 2*(⌊i.length⌋₊:ℝ) := by linarith only [hi,hN,Nat.lt_floor_add_one i.length]
    exact ((Nat.cast_le.mpr hk.le).trans b.count).trans
      ((mul_le_mul (le_abs_self _) hh hn'.le (abs_nonneg _)).trans_eq (by ring))
  have ht : b.t (k+1) ≤ 1 := (b.last _ hk).trans
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) g.beta.le) hn'.le))
  intro y j u hu l hl hlt
  let t := b.t (k+1)
  let f := (m.probes (Real.sqrt t)).p j y
  let T := t/(10*g.δ)
  let E := Ladder.leakage N (2*J)
  have herm : ‖u-v.R f‖^2 ≤ E/4*T^2 :=
    (v.ritz_distance hd he hu (hc y j)).trans (mul_le_mul_of_nonneg_right he' (sq_nonneg _))
  have hw : ‖f‖ ≤ 1 := norms _ (Real.sqrt_pos.mpr (b.pos _))
    (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using ht⟩) _ _
  let w := Real.sqrt (b.t (l+1))
  have hw' : 0 < w := Real.sqrt_pos.mpr (b.pos _)
  let D := i.length^packingPower J p
  have hD : 2 ≤ D := (radius J p hL).1
  have hr : D*w ≤ Real.sqrt t := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (b.pos _).le]
    exact hlt.le
  have hu' := (radius J p hL).2
  obtain ⟨a',ha⟩ := Patch.from_counts i b F G l
    (show D*w < (D+1)*w by linarith only [hw'])
    (uncrowded.local b F hf hu' (show l+1 < b.k from lt_of_le_of_lt hl hk))
    (uncrowded.local b G hg hu' (show l+1 < b.k by omega))
  have hcost : a'.total (v.R f) (2*w) ≤ E/4*T^2 := by
    have h₁ := hpower i.length hi hstep ht (by positivity : 0 < 2*w)
      (mul_le_mul_of_nonneg_right hD hw'.le) hr d hpre v a' f hw
    refine h₁.trans ?_
    rw [mul_right_comm _ _ ((_ / _) ^ α)]
    exact mul_le_mul_of_nonneg_right (budget hL hP (h₀.trans hi)
      (Nat.floor_le hL'.le) hn' hi hw' hα hp) (sq_nonneg _)
  have hhh := (a'.smoothed i b hn F G l ha (v.R f)).trans hcost
  refine (cheap i b hn F G l u (v.R f)).trans ?_
  change _ ≤ E*T^2
  linarith only [herm,hhh]

end Critical.Shield.Rings
