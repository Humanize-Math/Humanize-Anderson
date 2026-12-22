import Critical.TangentQuarticColumn

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance quarticNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000
set_option Elab.async false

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



variable {hj : j < s.grid.k} {F ρ q₀ : ℝ} {h}

theorem DualPanel.feedback (p : h.DualPanel hj z M C D₀ F) (hp : RateProbes s K)
    (Q : C(UnitTorus,ℝ)) (hρ : 1 ≤ ρ) (x : UnitTorus) :
    |h.frozenRate j z 0 (s.update i Q) x| ≤
      responseGain m*(priceAt s i*C^2*ρ)*Spatial.Gate.mass x ((range₀)+(r₁)) (r₀) Q +
        responseGain m*(priceAt s i * ‖Q‖ * F) := by
  have he : 0 ≤ priceAt s i := div_nonneg q.setup.nonneg (s.grid.pos _).le
  have hm := mass_nn x ((range₀)+(r₁)) (r₀) Q
  have hf := p.full.nonneg
  have hρ' := zero_le_one.trans hρ
  rw [mul_assoc (responseGain m),← mul_add]
  refine h.frozen_local_sensor _ _ _ (by positivity) x ?_
  intro y hy
  exact (p.gate hp i Q hρ y).trans
    (add_le_add (mul_le_mul_of_nonneg_left (mass_close x y Q hy) (by positivity)) le_rfl)

theorem DualPanel.restricted_block (p : h.DualPanel hj z M C D₀ F) (hp : RateProbes s K)
    (hi : i < j) (Q : C(UnitTorus,ℝ))
    {U V : Set UnitTorus} (hu : MeasurableSet U)
    (link : ∀ x ∈ U, Spatial.Gate.region x ((range₀)+(r₁)) (r₀) ⊆ V) (hρ : 1 ≤ ρ) :
    restricted U (h.frozenRate j z 0 (s.update i Q))/τ ≤
      blockFactor s C*ρ*(restricted V Q/(σ₀)) +
        2*responseGain m*(priceAt s i * ‖Q‖ * F)/τ := by
  have ht := s.grid.pos (j+1)
  have hσ := s.grid.pos (i+1)
  have he : 0 ≤ priceAt s i := div_nonneg q.setup.nonneg hσ.le
  have hm := m.size
  have hh := responseGain_nonneg m
  have hf := p.full.nonneg
  have hρ' := zero_le_one.trans hρ
  have hq := restricted_nn V Q
  have hb := restricted_bound Q (h.frozenRate j z 0 (s.update i Q)) (A:=responseGain m*(priceAt s i*C^2*ρ)) (B:=responseGain m*(priceAt s i * ‖Q‖ * F))
    (by positivity : 0 < (range₀)+(r₁)+2*(r₀)) hu link (by positivity)
    (by positivity) (p.feedback hp Q hρ)
  have hs := spread_squared hj hi
  refine (div_le_div_of_nonneg_right hb ht.le).trans ?_
  rw [mul_add,add_div]
  refine add_le_add ?_ (le_of_eq (by ring))
  have hd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by positivity :
      0 ≤ responseGain m*(priceAt s i*C^2*ρ))) hq) (by norm_num : (0:ℝ) ≤ 2)
  refine (div_le_div_of_nonneg_right hd ht.le).trans_eq ?_
  unfold blockFactor priceAt
  rw [div_eq_iff ht.ne']
  ring


theorem DualPanel.close_link (p : h.DualPanel hj z M C D₀ F) (hp : RateProbes s K)
    (hi : i < j) (Q : C(UnitTorus,ℝ)) (n : ℕ)
    (hq : τ ≤ q₀ * (σ₀)) (hρ : 1 ≤ ρ) :
    restricted (h.feasible z q₀ (n+1) j) (h.fed z i j Q)/τ ≤
      blockFactor s C*ρ*(restricted (h.feasible z q₀ n i) Q/(σ₀)) +
        2*responseGain m*(priceAt s i * ‖Q‖ * F)/τ := by
  let V := {x : UnitTorus | h.frozenMask j z x ≠ 0}
  have hv : MeasurableSet V := ((h.frozenMask j z).continuous.measurable
    (measurableSet_singleton (0:ℝ))).compl
  have hh : MeasurableSet (h.feasible z q₀ (n+1) j) := feasible_meas _
  have hx : ∀ x ∉ V, h.fed z i j Q x = 0 := fun x hx =>
    h.frozen_inactive _ _ _ _ _ (not_not.mp hx)
  rw [restricted_active hh hv _ hx]
  refine p.restricted_block hp hi Q (hh.inter hv) ?_ hρ
  intro x hx y hy
  have hz := hx.1
  unfold feasible at hz
  rw [zone,Set.mem_setOf] at hz
  refine hz hx.2 i hi hq y ?_
  have hi' : r₀ ≤ r₁ := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hi.le) hj)
  have ht := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  change dist y x ≤ (range₀)+(r₁)+2*(r₀) at hy
  change dist y x < (m.C*(⌊A⌋₊:ℝ)+4)*(r₁)
  linarith only [hi',ht,hy]

end Room
end Gauge
end Critical.Shield.Method.Vary
