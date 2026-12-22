import Critical.AnnulusFreeGradientTwinNode
import Critical.SpatialFourthJitter
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinResponseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {h} {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {G : ℝ}

def drive (h : s.Room w) (j : ℕ) (z : ℕ → Ω) (x : UnitTorus) :=
  let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  m.d.spread hr (h.frozenOutput j z) x + Shield.j₀ (auxiliary s j z x)

theorem drive_bound (h : s.Room w) (j : ℕ) (z : ℕ → Ω) (x : UnitTorus) :
    ‖h.drive j z x‖ ≤ 2 := by
  let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hm : ‖m.d.spread hr (h.frozenOutput j z) x‖ ≤ 1 := by
    refine m.d.local_spread hr zero_le_one x ?_
    intro y _
    have ht := (h.frozenNode j).range (restore W z) y
    rw [Real.norm_eq_abs]
    exact (abs_of_nonneg ht.1).le.trans ht.2
  have hj : ‖Shield.j₀ (auxiliary s j z x)‖ ≤ 1/8 := by
    rw [Real.norm_eq_abs]
    exact j₀_bound _
  exact (norm_add_le _ _).trans ((add_le_add hm hj).trans (by norm_num))

theorem drive_pair (hj : j < s.grid.k) (hp : RateProbes s K)
    (hd : ProbeDifferential m (K^2/(δ₀)) L) (hz : h.FrozenClean j z) (hz' : h.FrozenClean j z')
    (hE : 0 ≤ E) (x : UnitTorus) (hη : auxiliary s j z x = auxiliary s j z' x)
    (he : ∀ y, dist y x ≤ r₁ → ‖h.frozenVector j z y-h.frozenVector j z' y‖ ≤ E) :
    ‖h.drive j z x - h.drive j z' x‖ ≤ L*E := by
  unfold drive
  rw [hη,add_sub_add_right_eq_sub]
  exact spread_node_pair hj hp hd hz hz' hE x he

theorem drive_response (ha : PairDifferential ψ 2 G) (D : Op)
    (hE : 0 ≤ E) (hU : 0 ≤ U) (hY : 0 ≤ Y) (x : UnitTorus)
    (he : ‖h.drive j z x - h.drive j z' x‖ ≤ L*E)
    (hj : j < s.grid.k) (hp : RateProbes s K) (hd : ProbeDifferential m (K^2/(δ₀)) L)
    (hv : ∀ y, dist y x ≤ r₁ → ‖h.frozenVector j z y-h.frozenVector j z' y‖ ≤ E)
    (hu : ∀ y, dist y x ≤ r₁ →
      ‖h.frozenVectorRate j z 0 D y-h.frozenVectorRate j z' 0 D y‖ ≤ U)
    (hy : ∀ y, dist y x ≤ r₁ → ‖h.frozenVectorRate j z' 0 D y‖ ≤ Y) :
    ‖h.frozenRate j z 0 D x-h.frozenRate j z' 0 D x‖ ≤ G*L*(1+L)*(U+E*Y) := by
  have hl := hd.nonneg
  have hg := zero_le_one.trans ha.positive
  obtain ⟨h₁,h₂⟩ := h.spread_rate_pair hj hp hd D hE hU hY x hv hu hy
  let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  let g (t : ℕ → Ω) := m.d.spread hr (h.frozenOutputRate j t 0 D) x
  refine (ha.compare (h.drive_bound j z x) (h.drive_bound j z' x) (g z) (g z')).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁
    (mul_le_mul he h₂ (norm_nonneg _) (by positivity))) hg).trans ?_
  linarith only [mul_nonneg (mul_nonneg hg (sq_nonneg L)) hU]

theorem drive_jitter (ha : PairDifferential ψ 2 G) (J : C(UnitTorus,ℝ))
    (hE : 0 ≤ E) (hL : 0 ≤ L) (x : UnitTorus) (hη : auxiliary s j z x = auxiliary s j z' x)
    (he : ‖h.drive j z x - h.drive j z' x‖ ≤ L*E) :
    ‖h.jitterImpulse j z J x-h.jitterImpulse j z' J x‖ ≤
      G*(L*E)*(jitter_control.choose*‖J x‖) := by
  let C := jitter_control.choose
  have hc : 0 ≤ C := jitter_control.choose_spec.1
  have h₀ : LipschitzWith ⟨C,hc⟩ Shield.j₀ :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq,Real.dist_eq]
      exact jitter_control.choose_spec.2 _ _
  have hx : ‖fderiv ℝ Shield.j₀ (auxiliary s j z' x)‖ ≤ C :=
    norm_fderiv_le_of_lipschitz ℝ h₀
  have hg := zero_le_one.trans ha.positive
  change ‖fderiv ℝ ψ (h.drive j z x) (fderiv ℝ Shield.j₀ (auxiliary s j z x) (J x)) -
    fderiv ℝ ψ (h.drive j z' x) (fderiv ℝ Shield.j₀ (auxiliary s j z' x) (J x))‖ ≤ _
  rw [hη,← ContinuousLinearMap.sub_apply]
  have hb := (ha.slope _ _ (h.drive_bound j z x) (h.drive_bound j z' x)).trans
    (mul_le_mul_of_nonneg_left he hg)
  exact ((fderiv ℝ ψ (h.drive j z x)-fderiv ℝ ψ (h.drive j z' x)).le_of_opNorm_le hb _).trans
    (mul_le_mul_of_nonneg_left ((fderiv ℝ Shield.j₀ _).le_of_opNorm_le hx _) (by positivity))

end Room
end Gauge
end Critical.Shield.Method.Vary
