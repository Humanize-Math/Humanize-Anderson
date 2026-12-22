import Critical.TangentSlotNearLinear
import PaperAlignment.ShapeSolveAgenda
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance solveZoneFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance solveZoneSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveZoneBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
variable {ρ : ℝ}
open Even.Pieces

theorem pack_term_moment (hk : k ≤ endIndex) (Y₀ : Rows Ω A) {p : Links N A θ k}
    (hp : p ∈ (d.pairs hk).active) (n : ℕ) :
    MemLp (fun q : (ℕ → Ω) × UnitTorus => (d.pack hk Y₀).perturb.term q.2 p q.1)
      n ((ν₀).prod volume) := by
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  exact term_lp W (d.pack hk Y₀).measures ((d.pairs hk).stencil (endLevel)) p hp n

theorem pack_term_integrable (hk : k ≤ endIndex) (Y₀ : Rows Ω A) :
    ∀ᵐ z ∂ν₀, ∀ p ∈ (d.pairs hk).active,
      Integrable (fun t => (d.pack hk Y₀).perturb.term t p z) volume := by
  refine (ae_ball_iff (d.pairs hk).active.countable_toSet).mpr (fun p hp => ?_)
  have hu := d.pack_term_moment hk Y₀ hp 1
  rw [Nat.cast_one,memLp_one_iff_integrable] at hu
  exact hu.prod_right_ae

theorem pack_near_spots {δ : ℝ} (hk : k ≤ endIndex) (Y₀ : Rows Ω A)
    (hi : i < s.grid.k) (hw : w ∈ Plate β J A) (nh : Tangent.Radii.window N M+2*annulus N θ+1 ≤ δ/2)
    (hφ : 2*φ.radius ≤ δ/2) (hm' : m.d.φ.radius ≤ δ/2)
    (hn : ∀ a : Fin k, R + δ/lattice N A θ k a + δ/2/lattice N A θ k a ≤ ρ)
    (x t : UnitTorus) {p : Links N A θ k} (hp : p ∈ (d.pairs hk).active) :
    let V := (d.pack hk Y₀).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x ρ), ∀ b ≤ i, ∀ y, dist y x ≤ R →
      (h₀).bareSpot (π₀) b (V.term t p z.1 - V.term t p z.2) y = 0 := by
  intro V
  by_cases he : dist x (place p.1 t) + δ/2/lattice N A θ k p.1.1.1 ≤ ρ
  · have hh : ∀ᵐ z ∂twins W (Metric.closedBall x ρ), V.term t p z.1 = V.term t p z.2 :=
      Lattice.same_edge W (d.grids hk) (d.pack hk Y₀).measures
        (fun a => level s N θ a)
        (fun a => (s.scheduled d.fit d.small (a.isLt.le.trans hk)).denominator (h₀))
        (fun a => (s.scheduled d.fit d.small (a.isLt.le.trans hk)).denominator_lower (h₀))
        t p hp nh he
    filter_upwards [hh] with z hz b hb y hy
    rw [hz,sub_self]
    simp only [Room.bareSpot,map_zero]
    rfl
  let B := (d.pairs hk).stencil (endLevel)
  let Y := (d.pack hk Y₀).measures
  have far : ∀ᵐ z ∂ν₀, ∀ b ≤ i, ∀ y, dist y x ≤ R →
      (h₀).bareSpot (π₀) b (V.term t p z) y = 0 := by
    filter_upwards [(Y.realize W B).identity p.1 t] with z hz
    intro b hb y hy
    let c := (h₀).channels b (Fin.last b)
    have hm : p ∉ Lattice.hits (lattice N A θ k) (annulus N θ) y t (δ) := by
      intro hu
      have hu' := (Finset.mem_filter.mp hu).2
      have h₁ := dist_triangle x y (place p.1 t)
      rw [dist_comm x y] at h₁
      have hh := h₁.trans_lt (add_lt_add_of_le_of_lt hy hu')
      exact he ((add_le_add_right hh.le _).trans (hn p.1.1.1))
    obtain ⟨hf,hu⟩ := Lattice.far (level:=fun a => level s N θ a)
      (d.grids hk) (endLevel) b c y t nh
      (d.near_channel hk hw hφ hm' (hb.trans hi.le) (Fin.last b)) p hp hm
    let g : c.signal →ₗ[ℝ] ℝ :=
      {toFun := fun u => u.val y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
    let T := c.lift.comp ((π₀) b)
    have hh : g (T (V.h t p.2)) = 0 := hf
    have hv : g (T (V.primitive t p.1 z)) = 0 := by
      change g (T ((Y.realize W B).U p.1 t z)) = 0
      rw [hz]
      exact hu _
    change g (T (V.term t p z)) = 0
    simp only [Motion.term,map_smul,map_sub,hh,hv,smul_zero,sub_zero]
  filter_upwards [(Twin.first ν₀ (OffBall.rawInfo W (Metric.closedBall x ρ)).le).quasiMeasurePreserving.ae far,
    (Twin.second ν₀ (OffBall.rawInfo W (Metric.closedBall x ρ)).le).quasiMeasurePreserving.ae far] with z h₁ h₂ b hb y hy
  let c := (h₀).channels b (Fin.last b)
  let T := c.signal.subtypeL.comp (c.lift.comp ((π₀) b))
  have heq : T (V.term t p z.1) y = T (V.term t p z.2) y :=
    (h₁ b hb y hy).trans (h₂ b hb y hy).symm
  change T (V.term t p z.1 - V.term t p z.2) y = 0
  rw [map_sub,ContinuousMap.sub_apply,heq,sub_self]

theorem pack_near_directions {δ : ℝ} (hk : k ≤ endIndex) (Y₀ : Rows Ω A)
    (hi : i < s.grid.k) (hw : w ∈ Plate β J A) (nh : Tangent.Radii.window N M+2*annulus N θ+1 ≤ δ/2)
    (hφ : 2*φ.radius ≤ δ/2) (hm : m.d.φ.radius ≤ δ/2)
    (hn : ∀ a : Fin k, R + δ/lattice N A θ k a + δ/2/lattice N A θ k a ≤ ρ)
    (x : UnitTorus) :
    let V := (d.pack hk Y₀).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x ρ), ∀ b ≤ i, ∀ y, dist y x ≤ R →
      (h₀).bareSpot (π₀) b (V.average volume z.1 - V.average volume z.2) y = 0 := by
  intro V
  let U := Metric.closedBall x ρ
  let G := {u : D₀ | ∀ b ≤ i, ∀ y, dist y x ≤ R → (h₀).bareSpot (π₀) b u y = 0}
  let T (b : ℕ) (y : UnitTorus) :=
    let c := (h₀).channels b (Fin.last b)
    (ContinuousMap.evalCLM ℝ y).comp
      (c.signal.subtypeL.comp (c.lift.comp ((π₀) b)))
  let TS := {p : D₀ →L[ℝ] ℝ | ∃ b ≤ i, ∃ y, dist y x ≤ R ∧ p = T b y}
  have ht : ∀ u, u ∈ G ↔ ∀ p ∈ TS, p u = 0 := by
    intro u
    constructor
    · rintro h _ ⟨b,hb,y,hy,rfl⟩
      exact h b hb y hy
    intro h b hb y hy
    exact h _ ⟨b,hb,y,hy,rfl⟩
  exact local_average_step (ξ := (volume : Measure UnitTorus)) (Twin.first ν₀ (OffBall.rawInfo W U).le)
    (Twin.second ν₀ (OffBall.rawInfo W U).le) V (d.pairs hk).active (fun _ => rfl)
    ((d.pack hk Y₀).measures.measured_raw W ((d.pairs hk).stencil (endLevel)))
    (d.pack_term_integrable hk Y₀) G (d.guard_closed x i R)
    (fun t _ hp => d.pack_near_spots hk Y₀ hi hw nh hφ hm hn x t hp) TS ht

theorem pack_near_zone (h : Regime C N θ) (hθ : 0 < θ) (hk : k ≤ endIndex) (Y₀ : Rows Ω A)
    (hi : i < s.grid.k) (hw : w ∈ Plate β J A) {S F : ℝ}
    (ht : rad k ≤ Real.sqrt S)
    (hF : nearThreshold m φ M ≤ F) (hr : Cubic.Warm.zone N F θ S ≤ R)
    (x : UnitTorus) :
    let V := (d.pack hk Y₀).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x R), ∀ b ≤ i, ∀ y, dist y x ≤ R/2 →
      (h₀).bareSpot (π₀) b (V.average volume z.1 - V.average volume z.2) y = 0 := by
  let L := N^(θ/2)+Real.log N
  let δ := F*L/4
  have hn := d.fit.positive
  have hφ := φ.radius_nonneg
  have hm := m.d.φ.radius_nonneg
  have hlog := Real.log_pos hn
  have hc : 1 ≤ N^(θ/2) := Real.one_le_rpow hn.le (by positivity)
  have he : 1 ≤ L := hc.trans (le_add_of_nonneg_right hlog.le)
  have hF' := (nearThreshold_pos m φ M).trans_le hF
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : nearThreshold m φ M ≤ F*L :=
    hF.trans (le_mul_of_one_le_right hF'.le he)
  have h₂ : Tangent.Radii.window N M+2*annulus N θ+1 ≤ δ/2 := by
    have hu := mul_le_mul_of_nonneg_right hF (zero_le_one.trans he)
    have h₃ := Nat.floor_le (by positivity : 0 ≤ N^(θ/2)/2)
    have h₄ : M*Real.log N ≤ |M| * L :=
      mul_le_mul (le_abs_self M) (le_add_of_nonneg_left (zero_le_one.trans hc))
        hlog.le (abs_nonneg _)
    change ((⌊N^(θ/2)/2⌋₊:ℕ):ℝ) ≤ _ at h₃
    change 16*(M*Real.log N)+2*((⌊N^(θ/2)/2⌋₊:ℕ):ℝ)+1 ≤ δ/2
    have h₅ : N^(θ/2) ≤ L := le_add_of_nonneg_right hlog.le
    unfold δ
    unfold nearThreshold at hu
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 4)) (by norm_num : (0:ℝ) ≤ 2))
    have h₆ : 0 ≤ (2*φ.radius + m.d.φ.radius)*L :=
      mul_nonneg (by positivity) (zero_le_one.trans he)
    linear_combination 16*h₄ + 2*h₃ + h₅ + he + h₆
  have h₇ : 16*|M|+2*φ.radius + m.d.φ.radius + 2 ≤ δ/2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 4)) (by norm_num : (0:ℝ) ≤ 2))
    unfold nearThreshold
    exact le_of_eq (by ring)
  refine d.pack_near_directions hk Y₀ hi hw h₂ (le_trans ?_ h₇) (le_trans ?_ h₇) ?_ x
  · linarith only [hm,abs_nonneg M]
  · linarith only [hφ,abs_nonneg M]
  intro a
  have hh := a.isLt.trans_le hk
  have h₃ := (d.fit.site_le h a.isLt.le hk).trans ht
  have h₄ := mul_le_mul_of_nonneg_left h₃ hδ.le
  have h₅ : 4*δ*Real.sqrt S ≤ R := by
    rw [show 4*δ=F*L by unfold δ;ring]
    exact hr
  rw [div_right_comm δ 2,div_eq_mul_inv _ (lattice N A θ k a:ℝ),lattice,inv_order hh]
  linarith only [h₄,h₅,mul_nonneg hδ.le (Real.sqrt_nonneg S)]

end Board
end Gauge
end Critical.Shield.Method.Vary
