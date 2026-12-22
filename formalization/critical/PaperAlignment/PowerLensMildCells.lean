import PaperAlignment.PowerLensMildGradient
import PaperAlignment.EarlierNearBound
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildCellsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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
local instance ulMildCellsiEarlierNearCellsMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance ulMildCellsiEarlierNearCellsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

variable {h} {ι : Type*} {μ : Measure (ℕ → Ω)} {d : ℕ}



variable {α : Type*} [MeasurableSpace α] {ρ : Measure α}

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_motion_gradient_pair (hG : 0 ≤ G)
    (hg : h.MildGlobalJump hσ n k z a κ r G) (hl : h.MildLocalJump hσ n k z a κ r G)
    (p : Atom) (x : UnitTorus) (u : Directions n)
    (hu : ∀ i, Supported (u i) (closedBall x (2*r))) :
    ‖Reading.shortJump a hσ z (h.jointRate (coord n) k z u) p‖ ≤
      (G*Real.exp (-κ*(dist p.1 p.2/r))) * (Real.exp (-(κ/2)*(dist x p.1/r)) * ‖u‖) := by
  have hb := hg p u
  have hc := hl p x u hu
  rw [neg_mul] at hb
  rw [←mul_assoc,mul_right_comm,neg_mul] at hc
  refine (motion_min_decay (mul_nonneg hG (norm_nonneg _)) hb hc).trans_eq ?_
  rw [show -(2*κ*(dist p.1 p.2/r)/2) = -κ*(dist p.1 p.2/r) by ring,
    show -(κ*(dist x p.1/r)/2) = -(κ/2)*(dist x p.1/r) by ring]
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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
local instance ulMildSumiEarlierNearSumMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance ulMildSumiEarlierNearSumBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

variable {h} {ι : Type*} {μ : Measure (ℕ → Ω)} {d : ℕ}



variable {α : Type*} [MeasurableSpace α] {ρ : Measure α}


set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_motion_split (b : Seed.Cover r) (h : s.Room w) (k : ℕ) (z : ℕ → Ω)
    (a : Contact (ℕ → Ω) β) (u : Directions n) (p : Atom) :
    Reading.shortJump a hσ z (h.jointRate (coord n) k z u) p =
      ∑ i, Reading.shortJump a hσ z (h.jointRate (coord n) k z (crudeCell b i u)) p := by
  conv_lhs => rw [←crudeCell_sum b u]
  simp only [Reading.shortJump,map_sum,ContinuousLinearMap.sum_apply,inner_sum,Finset.mul_sum]

theorem mild_motion_sep (hd : d ≠ 0) (hG : 0 ≤ G)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 < κ)
    (hh : ∀ᵐ z ∂μ, h.MildGlobalJump hσ n k z a κ r G ∧ h.MildLocalJump hσ n k z a κ r G)
    (p : Atom) (b : Seed.Cover r) (u : (ℕ → Ω) → Directions n)
    (hb : ∀ j, Capped μ d (fun z => crudeCell b j (u z)) Y) :
    Capped μ d (fun z => Reading.shortJump a hσ z (h.jointRate (coord n) k z (u z)) p)
      ((G*Real.exp (-κ*(dist p.1 p.2/r))) * (packing (κ/2) * Y)) := by
  refine motion_cells_cost (b:=b) hd (by positivity) hr hr' (by positivity) p.1
    (fun i z => crudeCell b i (u z)) hb ?_
  filter_upwards [hh] with z hz
  rw [mild_motion_split hσ b h]
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    mild_motion_gradient_pair hσ hG hz.1 hz.2 p _ _ (motion_supported hr b i (u z)))

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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
local instance ulMildPairiEarlierNearPairMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance ulMildPairiEarlierNearPairBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

variable {h} {ι : Type*} {μ : Measure (ℕ → Ω)} {d : ℕ}



variable {α : Type*} [MeasurableSpace α] {ρ : Measure α}


variable {D m₀ : ℝ} {p : Atom} {v u : Directions n} {z' : ℕ → Ω}

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_motion_gradient_change (hG : 0 ≤ G)
    (hr : 0 < r) (hk : 0 ≤ κ) (hd : D ≤ κ*(m₀/2))
    (hl : h.MildLocalJump hσ n k z a κ r G) (hl' : h.MildLocalJump hσ n k z' a κ r G)
    (hc : ∀ t : Directions n, ‖Reading.shortJump a hσ z (h.jointRate (coord n) k z t) p -
      Reading.shortJump a hσ z' (h.jointRate (coord n) k z' t) p‖ ≤ G * ‖t‖ * Real.exp (-D))
    (x : UnitTorus) (hu : ∀ i, Supported (u i) (closedBall x (2*r)))
    (hv : ∀ i, Supported (v i) (closedBall x (2*r)))
    (he : dist x p.1 ≤ m₀*r/2 → u = v) :
    ‖Reading.shortJump a hσ z (h.jointRate (coord n) k z u) p -
      Reading.shortJump a hσ z' (h.jointRate (coord n) k z' v) p‖ ≤
      (G*Real.exp (-(D/2))) * (Real.exp (-(κ/2)*(dist x p.1/r)) * (‖u‖+‖v‖)) := by
  let L := G*(‖u‖+‖v‖)
  have hL : 0 ≤ L := by unfold L; positivity
  let f := ‖Reading.shortJump a hσ z (h.jointRate (coord n) k z u) p -
    Reading.shortJump a hσ z' (h.jointRate (coord n) k z' v) p‖
  have hh : f ≤ L*Real.exp (-(κ*(dist x p.1/r))) := by
    refine (norm_sub_le _ _).trans ((add_le_add (hl p x u hu) (hl' p x v hv)).trans_eq ?_)
    unfold L
    rw [neg_mul]
    ring
  have hh' : f ≤ L*Real.exp (-D) := by
    rcases le_or_gt (dist x p.1) (m₀*r/2) with hx|hx
    · unfold f
      rw [← he hx]
      exact (hc u).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg v)) hG)
        (Real.exp_pos _).le)
    have h₁ : m₀/2 ≤ dist x p.1/r := (le_div_iff₀ hr).mpr (by linarith only [hx])
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (hd.trans (mul_le_mul_of_nonneg_left h₁ hk)))) hL)
  refine (motion_min_decay hL hh' hh).trans_eq ?_
  unfold L
  rw [show -(κ*(dist x p.1/r)/2) = -(κ/2)*(dist x p.1/r) by ring]
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildContrastFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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
local instance ulMildContrastiEarlierNearCompareMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance ulMildContrastiEarlierNearCompareBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

variable {h} {ι : Type*} {μ : Measure (ℕ → Ω)} {d : ℕ}



variable {α : Type*} [MeasurableSpace α] {ρ : Measure α}


variable {D m₀ : ℝ} {p : Atom} {v u : Directions n} {z' : ℕ → Ω}


set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_motion_contrast (hd : d ≠ 0) (hG : 0 ≤ G)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 < κ) (hc : D ≤ κ*(m₀/2))
    (b : Seed.Cover r) (z z' : α → (ℕ → Ω)) (u v : α → Directions n)
    (hh : ∀ᵐ w ∂ρ, h.MildLocalJump hσ n k (z w) a κ r G ∧ h.MildLocalJump hσ n k (z' w) a κ r G)
    (ht : ∀ᵐ w ∂ρ, ∀ t : Directions n, ‖Reading.shortJump a hσ (z w) (h.jointRate (coord n) k (z w) t) p -
      Reading.shortJump a hσ (z' w) (h.jointRate (coord n) k (z' w) t) p‖ ≤ G * ‖t‖ * Real.exp (-D))
    (he : ∀ᵐ w ∂ρ, ∀ i, dist (b.center i) p.1 ≤ m₀*r/2 →
      crudeCell b i (u w) = crudeCell b i (v w))
    (hu : ∀ i, Capped ρ d (fun w => crudeCell b i (u w)) Y)
    (hv : ∀ i, Capped ρ d (fun w => crudeCell b i (v w)) Y) :
    Capped ρ d (fun w => Reading.shortJump a hσ (z w) (h.jointRate (coord n) k (z w) (u w)) p -
      Reading.shortJump a hσ (z' w) (h.jointRate (coord n) k (z' w) (v w)) p)
      ((G*Real.exp (-(D/2))) * (packing (κ/2) * (Y+Y))) := by
  classical
  let c (i : Fin b.n) := Real.exp (-(κ/2)*(dist (b.center i) p.1/r))
  have hc' (i) : 0 ≤ c i := (Real.exp_pos _).le
  have hb (i) : ∃ f : α → ℝ, Bound ρ d f (Y+Y) ∧
      ∀ᵐ w ∂ρ, ‖crudeCell b i (u w)‖+‖crudeCell b i (v w)‖ ≤ f w := by
    obtain ⟨f,hf,hf'⟩ := hu i
    obtain ⟨g,hg,hg'⟩ := hv i
    exact ⟨_,hf.add hg hd, (hf'.and hg').mono fun _ ht => add_le_add ht.1 ht.2⟩
  choose f hf hmaj using hb
  have hf' (i) : Bound ρ d (fun w => c i * f i w) (c i * (Y+Y)) := by
    simpa only [Real.norm_of_nonneg (hc' i)] using (hf i).scale (c i)
  let F := G*Real.exp (-(D/2))
  have hF : 0 ≤ F := by unfold F; positivity
  have hs := (Bound.sum (C:=fun i => c i * (Y+Y)) (T:=fun i w => c i * f i w)
    hd Finset.univ (fun i _ => hf' i)).scale F
  rw [Real.norm_of_nonneg hF,← Finset.sum_mul] at hs
  refine ⟨_,hs.mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (crudeCell_weight b hr hr' (by positivity : 0 < κ/2) p.1) (hf (b.label p.1)).pos) hF),?_⟩
  filter_upwards [hh,ht,he,ae_all_iff.mpr hmaj] with w hw ht' he' hm
  rw [mild_motion_split hσ b h k (z w),mild_motion_split hσ b h k (z' w),← Finset.sum_sub_distrib,
    smul_eq_mul,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  exact (mild_motion_gradient_change hσ hG hr hk.le hc hw.1 hw.2 ht' _
    (motion_supported hr b i (u w)) (motion_supported hr b i (v w)) (he' i)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm i) (hc' i)) hF)

end Room
end Gauge
end Critical.Shield.Method.Vary
end

