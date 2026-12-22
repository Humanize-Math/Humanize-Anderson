import Critical.AnnulusFreeGradientTwinDomain
import Critical.AnnulusFreeGradientTwinError
import Critical.AnnulusFreeGradientTwinHalfSum
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinPastInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Spatial.Fourth Tangent.FreeSum
variable {κ Z c H b D₁ : ℝ} {S : Set UnitTorus}


variable {I : ℝ}

def pastRate (G L : ℝ) (hk : 0 < κ) (D₁ H Z : ℝ) :=
  pairedGain G L * (Real.exp κ * layerUnit hk D₁ H Z) * Real.sqrt (decayVolume hk)

theorem pastRate_nonneg (hg : 0 ≤ pairedGain G L) (hk : 0 < κ) (D₁ H : ℝ) (hz : 0 ≤ Z) :
    0 ≤ pastRate G L hk D₁ H Z := by
  have := layerUnit_nonneg hk D₁ H hz
  unfold pastRate
  positivity

theorem ErrorBudget.block (a : h.ErrorBudget j c F) (hi : i < j)
    (hc : 0 ≤ c) (hf : 0 ≤ F) (Q : C(UnitTorus,ℝ)) :
    c*(‖s.update i Q‖*F) ≤
      Real.exp (-A) * τ * (priceAt s i * Spatial.Gate.energy Q) := by
  have hh := layer_update_energy s i Q
  have hp : 0 ≤ priceAt s i := div_nonneg q.setup.nonneg (s.grid.pos _).le
  have he := energy_nn Q
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hf) hc).trans ?_
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (a.previous i hi) (mul_nonneg hp he))

variable (p : h.PairedOn hj z z' S K M C F G L c κ Z H)
include p

theorem PairedOn.increment (e : h.ErrorBudget j c F) (hi : i < j)
    (hk : 0 < κ) (hr : r₁ ≤ 1/2) (hb : 1 ≤ b) (hC : 0 ≤ D₁) (hz : 0 ≤ Z)
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z') (j+1) (b+2) D₁)
    (hS : MeasurableSet S) (Q : C(UnitTorus,ℝ)) (hQ : ∀ y, h.frozenMask i z' y = 0 → Q y = 0)
    (hu : Spatial.Gate.energy Q ≤ I*σ₀) :
    c*restricted S (h.fed z i j Q - h.fed z' i j Q) ≤
      (pastRate G L hk D₁ H Z * Real.sqrt (scaleFraction s i j + 1/b) +
        pairedGain G L * Real.exp (-A)) * (τ*(q.setup.M*I)) := by
  have hσ := s.grid.pos (i+1)
  have ht := s.grid.pos (j+1)
  have hg := p.gain
  have hd := pastRate_nonneg hg hk D₁ H hz
  have hp : 0 ≤ priceAt s i := div_nonneg q.setup.nonneg hσ.le
  have h₁ : priceAt s i * Spatial.Gate.energy Q ≤ q.setup.M*I :=
    (mul_le_mul_of_nonneg_left hu hp).trans_eq (by unfold priceAt;field_simp;ring)
  have h₂ := e.block hi (zero_le_one.trans p.base) p.fee Q
  refine (p.layer hi hk hr hb hC hz ha hS Q hQ).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ ht.le) (by positivity))
    unfold pastRate
    exact le_of_eq (by ring)
  · refine (mul_le_mul_of_nonneg_left h₂ hg).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ ht.le) (by positivity))
    exact le_of_eq (by ring)

def pastPrice (q : Plan β) (G L : ℝ) (hk : 0 < κ) (D₁ H Z : ℝ) :=
  (pastRate G L hk D₁ H Z * (halfScaleBound q + 1) + pairedGain G L) * q.setup.M

theorem PairedOn.past (e : h.ErrorBudget j c F) (hk : 0 < κ)
    (hr : r₁ ≤ 1/2) (hb : 1 ≤ b) (hC : 0 ≤ D₁) (hz : 0 ≤ Z)
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z') (j+1) (b+2) D₁)
    (hS : MeasurableSet S) (Q : ℕ → C(UnitTorus,ℝ))
    (hQ : ∀ i < j, ∀ y, h.frozenMask i z' y = 0 → Q i y = 0)
    (hI : 0 ≤ I) (hu : ∀ i < j, Spatial.Gate.energy (Q i) ≤ I*s.grid.t (i+1))
    (hb' : (j:ℝ)*Real.sqrt (1/b) ≤ 1) (hA : (j:ℝ)*Real.exp (-A) ≤ 1) :
    c*restricted S (∑ i ∈ Finset.range j, (h.fed z i j (Q i) - h.fed z' i j (Q i))) ≤
      pastPrice q G L hk D₁ H Z * (I*τ) := by
  have ht := s.grid.pos (j+1)
  have hg := p.gain
  have hm := q.setup.nonneg
  have hd := pastRate_nonneg hg hk D₁ H hz
  refine (mul_le_mul_of_nonneg_left (restricted_sum S _ _) (zero_le_one.trans p.base)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i hi => p.increment e (Finset.mem_range.mp hi) hk hr hb
    hC hz ha hS (Q i) (hQ i (Finset.mem_range.mp hi)) (hu i (Finset.mem_range.mp hi)))).trans ?_
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_left_comm (j:ℝ)]
  have he := mul_le_mul_of_nonneg_left (half_remainder s hj hb') hd
  refine (mul_le_mul_of_nonneg_right (add_le_add he
    (mul_le_of_le_one_right hg hA)) (by positivity)).trans_eq ?_
  unfold pastPrice
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
