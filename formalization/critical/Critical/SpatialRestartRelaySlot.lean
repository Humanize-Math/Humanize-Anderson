import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.SpatialRestartRelayLenses
import Critical.SpatialRestartRelayMix
import Critical.TangentSlotNearEarlyMix
import Critical.TangentSlotNearReach
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relaySlotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance relaySlotSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relaySlotBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot


theorem relay_normal (hj : j ≤ endIndex) (X : TangentV) (z : Z₀) (p : Ends) :
    let a := d.site hj
    let T := d.supplied X hj (indices j) z
    let v := (forward (r₀) w.2.1.2.1 X).2.1
    Reading.report a.positive (d.current hj hj X z) p =
      ((a.S^3:ℝ):ℂ)* -slotOutput a z v T (normalPulse a p.1) (normalPulse a p.2) := by
  intro a T v
  unfold T
  rw [d.live_supplied hj hj,report_normal,d.current_eq,Shot.entry]
  rfl

theorem relay_graph {Z : Type} [MeasurableSpace Z] (a : Contact Z β) (z : Z) (v : State) (T : Op)
    {f g : H₀} {r P E D : ℝ} {x y : UnitTorus}
    (hP : 0 ≤ P) (hv : ‖kinetic v‖ ≤ a.S*D)
    (hf : EarlyLeg a z f x r P E) (hg : EarlyLeg a z g y r P E) :
    a.S^3*‖slotOutput a z v T f g‖ ≤ (4*P^2*a.S)*(D+‖T‖) := by
  have hs := a.positive
  have hd : 0 ≤ D := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv) hs
  have h₁ : ‖kineticJet v (Shot.lift a z g)‖ ≤ 4*(a.S*D)*(P/a.S^2) := by
    refine (kineticJet_bound _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hv (by norm_num)) ?_ (norm_nonneg _) (by positivity))
    linarith only [hg.graph,norm_nonneg (torusFreeGenerator 1 (Shot.lift a z g))]
  have h₂ : ‖T (a.G z g)‖ ≤ ‖T‖*(P/a.S) :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hg.main (norm_nonneg T))
  have he : ‖slotOutput a z v T f g‖ ≤ P/a.S*(4*(a.S*D)*(P/a.S^2)+‖T‖*(P/a.S)) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul hf.main ?_ (norm_nonneg _) (by positivity))
    change ‖kineticJet v (Shot.lift a z g) + T (a.G z g)‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a.S^3)).trans ?_
  calc
    _ = P^2*a.S*(4*D+‖T‖) := by field_simp;ring
    _ ≤ _ := by linarith only [show 0 ≤ P^2*a.S*‖T‖ by positivity]

theorem relay_initial_bound (hj : j ≤ endIndex) (X : TangentV)
    {r P E D : ℝ} (hP : 0 ≤ P)
    (hv : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ (d.site hj).S*D)
    (hT : Capped ((ν₀).restrict ((h₀).safe (indices j))) 256 (d.supplied X hj (indices j)) D)
    (hleg : ∀ z x, EarlyLeg (d.site hj) z (normalPulse (d.site hj) x) x r P E)
    (p : Ends) :
    Capped ((ν₀).restrict ((h₀).safe (indices j))) 256
      (fun z => Reading.report (d.site hj).positive (d.current hj hj X z) p)
      (4*P^2*(d.site hj).S*(2*D)) := by
  obtain ⟨Y,hY,hy⟩ := hT
  have hn := hY.pos
  have hc : Bound ((ν₀).restrict ((h₀).safe (indices j))) 256 (fun _ => D) D :=
    (Bound.constant (μ:=ν₀) (Real.norm_of_nonneg hn).le).mono_measure Measure.restrict_le_self
  have hs := (d.site hj).positive
  rw [two_mul]
  refine (hc.add hY (by decide)).capped.weighted (by positivity) ?_
  filter_upwards [hy] with z hz
  rw [d.relay_normal hj X z p,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_neg]
  refine (relay_graph (d.site hj) z _ (d.supplied X hj (indices j) z) hP hv
    (hleg z _) (hleg z _)).trans ?_
  exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl hz).trans (le_abs_self _)) (by positivity)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem relay_twin_rows
    (a : Contact (ℕ → Ω) β) (V : (ℕ → Ω) → Op) (F : (ℕ → Ω) → ℂ) (v : State)
    {r P E D : ℝ} (hP : 1 ≤ P) (hE : 0 ≤ E) (he : E ≤ 1) (hv : ‖kinetic v‖ ≤ a.S*D)
    {Q : Set Z₀} (hq : MeasurableSet Q)
    (hT : Capped ((ν₀).restrict Q) 128 V D)
    (hleg : ∀ z x, EarlyLeg a z (normalPulse a x) x r P E)
    (h₁ : MeasurePreserving Prod.fst μ ν₀) (h₂ : MeasurePreserving Prod.snd μ ν₀)
    (p : Ends)
    (hslot : ∀ z, F z = ((a.S^3:ℝ):ℂ)* -slotOutput a z v (V z)
      (normalPulse a p.1) (normalPulse a p.2))
    (hpair : ∀ᵐ z ∂μ, z.1 ∈ Q → z.2 ∈ Q →
      let G := fun w y => a.G w (normalPulse a y)
      ‖G z.1 p.1 - G z.2 p.1‖ ≤ E/a.S ∧
      ‖G z.1 p.2 - G z.2 p.2‖ ≤ E/a.S ∧
      ∀ u : UnitTorusDomain, Alarm.Inside (u:H₀) p.2 r →
        V z.1 (u:H₀) = V z.2 (u:H₀)) :
    Capped (μ.restrict (Q ×ˢ Q)) 128 (fun z => F z.1-F z.2)
      (2*((a.S^3*earlyCost P E a.S)*(2*D))) := by
  have hs := a.positive
  have hb := earlyCost_nn P E a.S
  refine early_twins h₁ h₂ hq hT (mul_nonneg (pow_nonneg hs.le 3) hb) ?_
  filter_upwards [ae_restrict_of_ae hpair,ae_restrict_mem (hq.prod hq)] with z hz ht
  obtain ⟨hf,hg,hu⟩ := hz ht.1 ht.2
  rw [hslot z.1,hslot z.2,←mul_sub,neg_sub_neg,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hs.le 3),norm_sub_rev,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs.le 3)
  refine (early_twin v (V z.1) (V z.2) hP hE (hleg z.2 _) (hleg z.1 _) hf hg hu).trans ?_
  exact early_difference_fee hs hP hE he hv hT.pos (by positivity)

theorem relay_initial_difference (hj : j ≤ endIndex) (X : TangentV)
    {r P E D : ℝ} (hP : 1 ≤ P) (hE : 0 ≤ E) (he : E ≤ 1)
    (hv : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ (d.site hj).S*D)
    {Q : Set Z₀} (hq : MeasurableSet Q)
    (hT : Capped ((ν₀).restrict Q) 128 (d.supplied X hj (indices j)) D)
    (hleg : ∀ z x, EarlyLeg (d.site hj) z (normalPulse (d.site hj) x) x r P E)
    (h₁ : MeasurePreserving Prod.fst μ ν₀) (h₂ : MeasurePreserving Prod.snd μ ν₀)
    (p : Ends)
    (hpair : ∀ᵐ z ∂μ, z.1 ∈ Q → z.2 ∈ Q →
      let a := d.site hj
      let F := fun w y => a.G w (normalPulse a y)
      ‖F z.1 p.1 - F z.2 p.1‖ ≤ E/a.S ∧
      ‖F z.1 p.2 - F z.2 p.2‖ ≤ E/a.S ∧
      ∀ u : UnitTorusDomain, Alarm.Inside (u:H₀) p.2 r →
        d.supplied X hj (indices j) z.1 (u:H₀) = d.supplied X hj (indices j) z.2 (u:H₀)) :
    let S := (d.site hj).S
    Capped (μ.restrict (Q ×ˢ Q)) 128 (d.reportDelta hj hj X p)
      (2*((S^3*earlyCost P E S)*(2*D))) := by
  exact relay_twin_rows (d.site hj) (d.supplied X hj (indices j))
    (fun z => Reading.report (d.site hj).positive (d.current hj hj X z) p)
    (forward (r₀) w.2.1.2.1 X).2.1 hP hE he hv hq hT hleg h₁ h₂ p
    (fun z => d.relay_normal hj X z p) hpair

end Board
end Gauge
end Critical.Shield.Method.Vary
