import Critical.SpatialFourthGeometry

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGradientLayoutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance freeGradientLayoutSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeGradientLayoutBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


set_option Elab.async false
open Shot Alarm.OffBall

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {κ Q ℋ : ℝ}

variable {C : ℝ}
private def gradient_patch_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (R C : ℝ)
    (Q : C(UnitTorus,ℝ)) : Prop :=
  let p := (Seed.cover (Real.sqrt_pos.mpr ha)).some
  let t := (Seed.cover (Real.sqrt_pos.mpr hb)).some
  ∀ u, ((p.litNear (fun i => ∃ y, p.label y = i ∧ Q y ≠ 0) (t.center u)
    (R*Real.sqrt a)).card:ℝ) ≤ C

private theorem gradient_matching {a b a' b' : ℝ} {ha : 0 < a} {hb : 0 < b}
    {ha' : 0 < a'} {hb' : 0 < b'} {Q Q' : C(UnitTorus,ℝ)}
    (h₁ : a = a') (h₂ : b = b') (h₃ : Q = Q') :
    gradient_patch_limit ha hb R C Q → gradient_patch_limit ha' hb' R C Q' := by
  subst a' b' Q'
  exact id


private theorem layout_count {γ : ℝ} (hγ : 0 < γ) (L : ℝ) :
    ∀ᶠ A : ℝ in atTop, 1 ≤ Real.exp (γ*A) ∧ L*A ≤ Real.exp (γ*A) := by
  filter_upwards [eventually_ge_atTop (4*L/γ^2),eventually_ge_atTop (0:ℝ)] with A ha hA
  have he := (div_le_iff₀ (by positivity : 0 < γ^2)).mp ha
  have hh : γ*A/2 ≤ Real.exp (γ*A/2) := by linarith only [Real.add_one_le_exp (γ*A/2)]
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at hs
  exact ⟨Real.one_le_exp_iff.mpr (by positivity),le_trans
    (by nlinarith only [mul_le_mul_of_nonneg_right he hA]) hs⟩

theorem gradient_layout (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (prof : m.Profiles)
    (hb : 0 < B) (hκ : 0 < κ) (hQ : 0 ≤ Q) (hh : Q+10 ≤ ℋ) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      (v : Gauge W φ m B (-w.1)) {k : ℕ}, k ≤ s.grid.k → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
      s.grid.logPoint k < -β*(-w.1) → Trajectory.Body.Safe β J (-w.1) w.2.1 →
      LockedTests W φ (v.lockedSample w.2.1) k κ ℋ →
      ∃ (b : ℝ) (E : Set (ℕ → Ω)), 1 ≤ b ∧ max (k:ℝ) (Real.exp (γ*A)) ≤ b ∧
        MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-Q*A) ∧
        ∀ z ∉ E, ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C := by
  obtain ⟨n,C,γ₀,hC,hγ₀,h₁⟩ := arranged (J:=J) W φ m prof hb hκ hQ hh
  refine ⟨C,γ₀,hC,hγ₀,?_⟩
  intro γ hγ he
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h₁ hγ he)
  filter_upwards [eventually_ge_atTop M,layout_count hγ q.setup.loss.K] with A ha hu
  intro s w h v k hk hl hf ht hx hv
  obtain ⟨hk',hv'⟩ := early_times v hl hf hk ht
  obtain ⟨E,hE,hp,hy⟩ := hM (-w.1) (ha.trans hl) (h.aligned v hf) rfl hx hk' hv
  have hb' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hγ.le)
  refine ⟨Real.exp (γ*(-w.1)),E,hu.1.trans hb',
    max_le ((Nat.cast_le.mpr hk).trans (s.grid.count.trans (hu.2.trans hb'))) hb',hE,
    hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr hQ))) (by norm_num)),?_⟩
  intro z hz
  obtain ⟨F,hF,hF'⟩ := hy z hz
  have hmask (l : ℕ) (hi : l < k) : F l = h.frozenMask l z := by
    refine (hF' _ hi).trans (h.frozen_aligned_mask _ hf ?_ z).symm
    intro i hi'
    exact (hv' i (hi'.trans hi)).symm.trans (congrFun (v.mesh_eq w.2.1).2 i)
  intro j hj
  let r := v.mesh w.2.1
  exact gradient_matching (ha:=r.pos (j+1)) (hb:=r.pos (j+1+1))
    (ha':=s.grid.pos (j+1)) (hb':=s.grid.pos (j+1+1)) (R:=Real.exp (γ*(-w.1))+2) (C:=C)
    (hv' _ hj.le) (hv' _ hj) (hmask _ (Nat.lt_of_succ_lt hj)) (hF.2 j hj)

end Room
end Gauge
end Critical.Shield.Method.Vary
