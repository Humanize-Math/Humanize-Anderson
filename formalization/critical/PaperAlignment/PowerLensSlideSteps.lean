import PaperAlignment.PowerLensSlideOld

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingContactObserveSteps : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

open Shot.Backheat Room Shot.Thermal Tangent.FreeSum Alarm.OffBall
variable [HeatRatio]
variable {r D γ : ℝ} {a v o : ℕ}


variable {G κ : ℝ} {E : Set (ℕ → Ω)}

def SlidingLensMotionObserved (d : Board s w N θ M) (X : TangentV) (H : ℝ)
    (a v o : ℕ) (e : s.Shot y) (κ : ℝ) (E : Set (ℕ → Ω)) :=
  ∀ {k j} (_hk : k ≤ endIndex) (hj : j < endIndex),
    rad k ≤ Real.exp y → Real.exp y ≤ A^a*rad j → A^23*rad j ≤ Real.exp y →
    ∀ {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
       (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.SlidingGate y (T l)) →
       MeasurableSet (⋃ l ∈ I, T l) →
       ∀ u : PT, Capped ((ν₀).restrict (E ∩ (⋃ l ∈ I, T l))) 128
         (fun z => Reading.shortReport (d.point e).positive hσ (d.pointMotion e j X z) u)
         (Real.exp (-κ*(dist u.1 u.2/Real.exp y))*((A^v)⁻¹*d.mildFullMajor hσ X H k))

theorem sliding_lens_motion_observed (e : s.Shot y)
    (hreg : Regime C N θ) (hw : 2*(16*|M|+2) ≤ N) (hn : 64 ≤ N)
    (hy : y ≤ -β*A) (hu : Real.exp y ≤ 1)
    (hk : 0 < κ) (hk' : packing (κ/2) ≤ A) (hg : 0 ≤ G) (hg' : G ≤ A)
    (hE : MeasurableSet E) (ha : d.MildMotionGradient e hσ E κ G)
    (hc : d.SlidingLensMotionCut hσ X H a (v+2+(2*a+1)) o) :
    d.SlidingLensMotionObserved hσ X H a v o e κ E := by
  intro k j hk₁ hj hs ht hd ι I T hI hT hS u
  let S := ⋃ l ∈ I, T l
  obtain ⟨b⟩ := Seed.cover (d.fit.pos hj.le)
  obtain ⟨c⟩ := Seed.cover (Real.exp_pos y)
  obtain ⟨hr,hw'⟩ := contact_stretch hreg hw hn d.fit.low (d.fit.pos hj.le) hd
  have hf := fun l => hc hk₁ hj hs ht hy (d.fit.pos hj.le) hr hw' b l I T hI hT
  have hm := fun l => contact_masked_cover b hS c l
    ((by linarith only [hn] : (49:ℝ) ≤ N).trans d.fit.low)
    (d.fit.pos hj.le) (hr.trans hu) (Real.exp_pos _) ht (d.annularVelocity hj X) hf
  have hh : ∀ᵐ z ∂(ν₀).restrict (E ∩ S), z ∈ E ∩ S := ae_restrict_mem (hE.inter hS)
  have hp := d.mild_motion_separation e hσ hj X (by decide : 128 ≠ 0) hu hk hg
    (μ:=(ν₀).restrict (E ∩ S)) Measure.restrict_le_self
    (by filter_upwards [hh,ae_mono Measure.restrict_le_self ha] with z hz hz'; exact hz' hz.1)
    c (fun l => (hm l).capped.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) u
  have hA := s.pos
  exact hp.mono (contact_thermal_power hA hk' hg hg'
    (nonneg_of_mul_nonneg_right (hm (c.label u.1)).pos (by positivity)) v _)


end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingContactPrefixSteps : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

open Shot.Backheat Room Shot.Thermal Tangent.FreeSum Alarm.OffBall
variable [HeatRatio]
variable {r D γ : ℝ} {a v o : ℕ}


variable {G κ : ℝ} {E : Set (ℕ → Ω)}



theorem sliding_motion_front_bound {e : s.Shot y} (hreg : Regime C N θ)
    (hk : k ≤ endIndex) (hs : rad k ≤ Real.exp y) (hl : 2/θ ≤ Real.log N)
    (hk' : 0 < κ) (hQ : 0 ≤ d.mildFullMajor hσ X H k)
    (ha : d.SlidingLensMotionObserved hσ X H a (v+1) o e κ E)
    {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω))
    (hI : (I.card:ℝ) ≤ A^o) (hT : ∀ l ∈ I, d.SlidingGate y (T l))
    (hS : MeasurableSet (⋃ l ∈ I, T l)) (u : PT) :
    ∃ V : (ℕ → Ω) → ℝ,
      Bound ((ν₀).restrict (E ∩ (⋃ l ∈ I, T l))) 128 V ((A^v)⁻¹*d.mildFullMajor hσ X H k) ∧
      ∀ᵐ z ∂(ν₀).restrict (E ∩ (⋃ l ∈ I, T l)), ∀ (i l : ℕ), l ≤ endIndex →
        Real.exp y ≤ A^a*rad i →
        ‖∑ j ∈ motionFront N A θ y i l, d.mildReport e hσ j X u z‖ ≤ V z := by
  let L := (Finset.range (endIndex)).filter
    (fun j => Real.exp y ≤ A^a*rad j ∧ A^23*rad j ≤ Real.exp y)
  let U := fun j => d.mildReport e hσ j X u
  let ν := (ν₀).restrict (E ∩ (⋃ l ∈ I, T l))
  let Q := d.mildFullMajor hσ X H k
  have hA := s.pos
  have h₁ : ∀ j ∈ L, Capped ν 128 (U j) ((A^(v+1))⁻¹*Q) := by
    intro j hj
    obtain ⟨hj,h₁,h₂⟩ := Finset.mem_filter.mp hj
    refine (ha hk (Finset.mem_range.mp hj) hs h₁ h₂ I T hI hT hS u).mono ?_
    have he := dist_nonneg (x:=u.1) (y:=u.2)
    apply mul_le_of_le_one_left (mul_nonneg (by positivity) hQ)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk'.le)
      (div_nonneg he (Real.exp_pos _).le))
  obtain ⟨V,hV,hV'⟩ := contact_sum_caps L h₁
  refine ⟨V,hV.mono ?_,?_⟩
  · have hc : (L.card:ℝ) ≤ A := by
      refine le_trans ?_ (contact_range_bound d.fit hl)
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    refine (mul_le_mul_of_nonneg_right hc (by unfold Q; positivity)).trans_eq ?_
    unfold Q
    rw [pow_succ]
    field_simp
    all_goals ring
  filter_upwards [hV'] with z hz i l hlu hi
  apply hz
  intro j hj
  obtain ⟨hj,hu⟩ := Finset.mem_filter.mp hj
  obtain ⟨hij,hjl⟩ := Finset.mem_Ico.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hjl.trans_le hlu),
    hi.trans (mul_le_mul_of_nonneg_left (contact_rad_mono d.fit hreg hij (hjl.le.trans hlu))
      (by positivity)),hu⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingContactRemainderSteps : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
attribute [local fun_prop] continuous_physicalHeatVector
variable {i : ℕ} {S : Set (ℕ → Ω)}


open Shot.Backheat Room Shot.Thermal Alarm.OffBall Alarm.Selection
variable {r κ D : ℝ} {a v o : ℕ}


section
variable [HeatRatio]
variable {Z : ℝ} {f : ℕ}


variable {G : ℝ} {D₀ D₁ : Set (ℕ → Ω)} {n : ℕ} {uσ : σ ≤ 1/100} {g : BriefRule q hσ}
  {b : EarlierDrift} {E₀ E₁ E₂ Y₀ Y₁ : (ℕ → Ω) → ℝ}
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "n₀" => (⌊A⌋₊:ℝ)


variable {E : Set (ℕ → Ω)}

def SlidingBeforeRecent (d : Board s w N θ M) (X : TangentV) (H : ℝ)
    (k : ℕ) (e : s.Shot y) (C : ℝ) (v o : ℕ) (D₀ D₁ E : Set (ℕ → Ω)) :=
  ∀ (u : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
    (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.SlidingGate y (T l)) →
    let μ := (ν₀).restrict ((d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ Eᶜ) ∩ (⋃ l ∈ I, T l))
    ∃ V : (ℕ → Ω) → ℝ,
      Bound μ 128 V (C*((A^v)⁻¹*d.mildFullMajor hσ X H k)) ∧
      ∀ᵐ z ∂μ, z ∈ d.good → z ∉ D₀ → z ∉ D₁ →
        ∀ {l : ℕ} (_h : k ≤ l) (hl : l ≤ endIndex),
          ‖d.shortRowEntry hσ hl X e.bound e.arc u z - d.RecentVelocity hσ e l X u z‖ ≤ V z

theorem sliding_before_recent (e : s.Shot y) (hk : k < endIndex)
    (hreg : Regime G N θ) (hl : 2/θ ≤ Real.log N) (hs : rad k ≤ Real.exp y)
    (hA : 256 ≤ A) (hZ : 30 ≤ Z) (hk' : 0 < κ)
    (hQ : 0 ≤ d.mildFullMajor hσ X H k)
    (hc : d.BriefChangesAt e hσ hk X)
    (hp : d.SlidingEarlierPaid hσ X H hk e Z C n v o D₀ D₁)
    (hE : MeasurableSet E)
    (hm : ∀ {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)), (∀ l ∈ I, d.SlidingGate y (T l)) →
            MeasurableSet (⋃ l ∈ I, T l))
    (ha : d.SlidingLensMotionObserved hσ X H (dep) (v+1) o e κ
      ((h₀).safe (s.grid.firstFace y) ∩ Eᶜ)) :
    d.SlidingBeforeRecent hσ X H k e (C+1) v o D₀ D₁ E := by
  intro u ι I T hI hT μ
  obtain ⟨B,hB,hB'⟩ := hp u I T hI hT
  obtain ⟨V,hV,hV'⟩ := d.sliding_motion_front_bound hσ hreg hk.le hs hl hk' hQ ha I T hI hT (hm I T hT) u
  have hμ : μ ≤ ν₀ := Measure.restrict_le_self
  refine ⟨_,((hB.mono_measure hμ).add hV (by decide)).mono ?_,?_⟩
  · rw [add_mul,one_mul]
  have h₀' := ((h₀).safe_meas e.bound).inter hE.compl
  filter_upwards [ae_mono hμ hB',hV',ae_mono hμ (d.short_entry_restart e hσ X),
    ae_mono hμ hc,ae_restrict_mem (μ:=ν₀) (h₀'.inter (hm I T hT))]
    with z h₁ h₂ h₃ h₄ hz hgood hd₀ hd₁ l hkl hlu
  obtain ⟨j,hb,hu,hp⟩ := h₁ hgood hd₀ hd₁ hz.2
  let i := candidate θ (chosenPower Z) k j
  have hi : i ≤ k := candidate_le j.val
  have ha := s.pos
  have hn : 0 < (n₀) := by linarith only [hA,Nat.lt_floor_add_one A]
  have hstart : Real.exp y ≤ A^(dep)*rad i := by
    refine ((div_le_iff₀ (by positivity : 0 < (n₀)^(dep))).mp hb).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn.le (Nat.floor_le ha.le) _)
      (d.fit.pos (hi.trans hk.le)).le
  have hend := contact_motion_gap hA hZ (d.fit.pos (hi.trans hk.le)).le hu
  have hsum := motion_partition_at d.fit hreg (hi.trans hkl) hlu hend
    (fun j => d.mildReport e hσ j X u z)
  have he := h₃ i l (hi.trans hkl) hlu u
  rw [h₄ hgood hz.1.1 i hi u] at he
  change _ = d.shortPointOld e hσ (hi.trans hk.le) X z u -
    d.shortJumpEdge e hσ (hi.trans hk.le) X z u +
      ∑ j ∈ Finset.Ico i l, d.mildReport e hσ j X u z at he
  rw [he,hsum,←add_assoc,RecentVelocity,add_sub_cancel_right]
  exact (norm_add_le _ _).trans (add_le_add hp (h₂ i l hlu hstart))

end


end Board
end Gauge
end Critical.Shield.Method.Vary
end

