import Critical.TransitBoardJumpCloud

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardJumpPriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
 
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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance boardJumpPriorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance boardJumpPriorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

local notation "η₁" => (1/100000000 : ℝ)
variable {D ε : ℝ} {n o l₀ : ℕ} {g δ : ℝ}
variable {b} [IsFiniteMeasure μ]


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Spaced.end_prior {D : ℝ} {n : ℕ} (hP : b.Spaced (t-1) D n s.terminalCut)
    (hl : l ≤ s.grid.k) (_ho : s.terminalCut ≤ l) (hk : s.terminalCut < s.grid.k)
    (ht : t = -β*A) :
    ∃ pick : Fin (2*n+1) → ℕ, ∃ hi : ∀ a, pick a < s.terminalCut,
      (∀ a, b.containsReading (t-1) D (pick a)) ∧
      (∀ a, 4*s.grid.t (pick a+1) ≤ radiusTime t ∧
        radiusTime t ≤ A^(panelPower n)*s.grid.t (pick a+1)) ∧
      ∀ p : Ends, ∀ z, EndDensity h n (panelPower n) z →
        ∃ a, priorShot (h:=h) (s.full_trial (Nat.succ_le_of_lt (hi a) |>.trans_lt hk)) l t p z := by
  obtain ⟨pick,hp,h₂⟩ := hP
  have ha' : 16 ≤ A := by linarith only [s.large]
  have h₀ (a) : pick a < s.terminalCut := (hp a).2.1
  have he : s.grid.t (s.terminalCut+1) = radiusTime t := by rw [ht]; exact end_time le_rfl hk
  have hk' : s.grid.t s.grid.k = radiusTime t := by rw [ht,final_time]
  have h₁ (a) : radiusTime t ≤ A^(panelPower n)*s.grid.t (pick a+1) :=
    he.ge.trans ((hp a).2.2.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith only [ha'] : 1 ≤ A)
        (show thermalSpan n ≤ panelPower n by unfold thermalSpan panelPower; omega))
      (s.grid.pos _).le))
  have hr : Real.exp t ≤ Real.sqrt (s.grid.t s.grid.k) := by
    rw [hk',radiusTime,Real.sqrt_sq (Real.exp_pos _).le]
  refine ⟨pick,h₀,fun a => (hp a).1,fun a => ⟨?_,h₁ a⟩,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith only [ha'] : 4 ≤ A)
      (s.grid.pos _).le).trans ((hp a).2.2.1.trans_eq he)
  intro p z hz
  obtain ⟨a,hs⟩ := end_choose h hl hr p pick
    (fun a => s.grid.t (pick a+1)) (fun _ => s.grid.pos _) h₂
    (fun a => hk'.le.trans (h₁ a))
    (fun _ _ h₃ h₄ => s.grid.increasing (Nat.succ_le_succ h₃) ((Nat.succ_le_of_lt h₄).trans hl)) hz
  refine ⟨a,?_⟩
  rw [priorShot,panel_time ((Nat.succ_le_of_lt (h₀ a)).trans_lt hk),
    first_full s ((Nat.succ_le_of_lt (h₀ a)).trans_lt hk)]
  exact hs


variable (b)
theorem end_aligned_limit {D : ℝ} {S : Set Z₀}
    (hS : MeasurableSet S)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (ho : s.terminalCut ≤ l)
    (hk : s.terminalCut < s.grid.k) (he : t = -β*A)
    (hI : b.Spaced (t-1) D n s.terminalCut)
    (hcloud : ∀ z ∈ S, EndDensity h n (panelPower n) z)
    {Y₀ : ℝ} (p : Ends)
    (hest : ∀ i, ∀ hi : i < s.terminalCut, b.containsReading (t-1) D i →
      4*s.grid.t (i+1) ≤ radiusTime t →
      radiusTime t ≤ A^(panelPower n)*s.grid.t (i+1) →
      let r := s.full_trial ((Nat.succ_le_of_lt hi).trans_lt hk)
      let E := S ∩ {z | priorShot (h:=h) r l t p z}
      Capped ((ν₀).restrict E) 128 (b.priorValue k X v a r hl ht p)
        (Y₀/radiusTime t^3))
    (hchange : ∀ i, i < l → 4*s.grid.t (i+1) ≤ radiusTime t →
      radiusTime t ≤ A^(panelPower n)*s.grid.t (i+1) →
      Capped ((ν₀).restrict S) 16 (changeJet (h.contact hl ht)
        (b.earlierJet k X v a i) (b.earlierJet k X v a l) p) (Y/radiusTime t^3)) :
    Capped ((ν₀).restrict S) 16
      (h.terminalLive hl ht v ((b.terminalMotion k X).response l) a p)
      ((((2*n:ℕ):ℝ)+1)*((Y₀+Y)/radiusTime t^3)) := by
  obtain ⟨pick,hi,hread,hb,hcov⟩ := hI.end_prior (h:=h) hl ho hk he
  let r := fun j => s.full_trial ((Nat.succ_le_of_lt (hi j)).trans_lt hk)
  let E := fun j => S ∩ {z | priorShot (h:=h) (r j) l t p z}
  have hm (j) : MeasurableSet (E j) := hS.inter (prior_meas _ _ _ _)
  let f := h.terminalLive hl ht v ((b.terminalMotion k X).response l) a p
  have hf (j) : Capped ((ν₀).restrict (E j)) 16 f ((Y₀+Y)/radiusTime t^3) := by
    have hu := hest _ (hi j) (hread j) (hb j).1 (hb j).2
    have hv := (hchange _ ((hi j).trans_le ho) (hb j).1 (hb j).2).mono_measure
      (Measure.restrict_mono (show E j ⊆ S from inter_subset_left) le_rfl)
    rw [add_div]
    refine priced_difference (hm j) hu hv ?_
    intro z _
    have he := b.earlier_identity k X v a (r j) hl ht p z
    have h₀ : b.earlierJet k X v a (pick j) =
        b.earlierJet k X v a (s.grid.firstFace (s.grid.logPoint (pick j+1))) :=
      congrArg (b.earlierJet k X v a) (first_full s ((Nat.succ_le_of_lt (hi j)).trans_lt hk)).symm
    rw [h₀]
    exact he
  have hx := covered_slots (E:=Sᶜ) E hm hf (fun z hz _ => by
    have hv := not_not.mp hz
    obtain ⟨j,hj⟩ := hcov p z (hcloud z hv)
    exact ⟨j,hv,hj⟩)
  rw [compl_compl] at hx
  refine (hx.mono_measure Measure.restrict_le_self).major ?_
  filter_upwards [ae_restrict_mem hS] with z hz
  rw [Set.indicator_of_mem hz]




end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
