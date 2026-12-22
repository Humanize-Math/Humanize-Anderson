import Critical.TangentSlotDirections
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
variable {ρ : ℝ}
open Even.Pieces

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem near_channel {δ : ℝ} (hk : k ≤ endIndex) (hw : w ∈ Plate β J A) (hφ : 2*φ.radius ≤ δ/2)
    (hm : m.d.φ.radius ≤ δ/2) (hl : l ≤ s.grid.k) (i : Fin (l+1)) (u : Fin k)
    (hi : i.val ≤ level s N θ u) :
    ((h₀).channels l i).ε*((h₀).channels l i).φ.radius ≤
      δ/2/(lattice N A θ k u:ℝ) := by
  have hh := u.isLt.trans_le hk
  have h₁ := d.fit.pos hh.le
  rw [div_eq_mul_inv _ (lattice N A θ k u:ℝ),lattice,inv_order hh]
  rw [mul_comm (δ/2)]
  rw [channels]
  split
  · have hphase : -A + Real.log N/100 ≤ Tangent.Radii.phase N A θ u := by
      rw [←d.fit.time_zero]
      unfold Tangent.Radii.phase
      rw [Nat.cast_zero,sub_zero]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (sub_le_self _ (Nat.cast_nonneg _)) d.fit.width.le) _
    have he : (h₀).data.i.ε ≤ 2*rad u := by
      rw [show (h₀).data.i.ε = Real.exp (-(-w.1)) from record_scale (h₀).pos w.2.1]
      have hq := Real.exp_le_exp.mpr (show -(-w.1) ≤ Tangent.Radii.phase N A θ u by
        linarith only [hphase,hw.1,Real.log_pos d.fit.positive])
      linarith only [hq,(d.fit.brackets hh.le).1]
    change (h₀).data.i.ε*φ.radius ≤ _
    exact (mul_le_mul_of_nonneg_right he φ.radius_nonneg).trans
      (by linarith only [mul_le_mul_of_nonneg_left hφ h₁.le])
  · have he := (s.grid.logPoint_mono hi).trans (s.scheduled d.fit d.small hh.le).arc.1
    rw [Mesh.logPoint,min_eq_left ((Nat.le_of_lt_succ i.isLt).trans hl)] at he
    have hu := (Real.log_le_log_iff (Real.sqrt_pos.mpr (s.grid.pos _)) h₁).mp he
    exact mul_le_mul hu hm m.d.φ.radius_nonneg h₁.le

theorem near_spots {δ : ℝ} (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < s.grid.k) (hw : w ∈ Plate β J A) (nh : Tangent.Radii.window N M+2*annulus N θ+1 ≤ δ/2)
    (hφ : 2*φ.radius ≤ δ/2) (hm' : m.d.φ.radius ≤ δ/2)
    (hn : ∀ a : Fin k, R + δ/lattice N A θ k a + δ/2/lattice N A θ k a ≤ ρ)
    (x t : UnitTorus) {p : Links N A θ k} (hp : p ∈ (d.pairs hk).active) :
    let V := (d.motion hk X).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x ρ), ∀ b ≤ i, ∀ y, dist y x ≤ R →
      (h₀).bareSpot (π₀) b (V.term t p z.1 - V.term t p z.2) y = 0 := by
  intro V
  by_cases he : dist x (place p.1 t) + δ/2/lattice N A θ k p.1.1.1 ≤ ρ
  · have hh : ∀ᵐ z ∂twins W (Metric.closedBall x ρ), V.term t p z.1 = V.term t p z.2 :=
      Lattice.same_edge W (d.grids hk) (d.motion hk X).measures
        (fun a => level s N θ a)
        (fun a => (s.scheduled d.fit d.small (a.isLt.le.trans hk)).denominator (h₀))
        (fun a => (s.scheduled d.fit d.small (a.isLt.le.trans hk)).denominator_lower (h₀))
        t p hp nh he
    filter_upwards [hh] with z hz b hb y hy
    rw [hz,sub_self]
    simp only [Room.bareSpot,map_zero]
    rfl
  let B := (d.pairs hk).stencil (endLevel)
  let Y := (d.motion hk X).measures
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

theorem near_directions {δ : ℝ} (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < s.grid.k) (hw : w ∈ Plate β J A) (nh : Tangent.Radii.window N M+2*annulus N θ+1 ≤ δ/2)
    (hφ : 2*φ.radius ≤ δ/2) (hm : m.d.φ.radius ≤ δ/2)
    (hn : ∀ a : Fin k, R + δ/lattice N A θ k a + δ/2/lattice N A θ k a ≤ ρ)
    (x : UnitTorus) :
    let V := (d.motion hk X).perturb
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
    ((d.motion hk X).measures.measured_raw W ((d.pairs hk).stencil (endLevel)))
    (d.term_integrable hk X) G (d.guard_closed x i R)
    (fun t _ hp => d.near_spots hk X hi hw nh hφ hm hn x t hp) TS ht

end Board
end Gauge
end Critical.Shield.Method.Vary

