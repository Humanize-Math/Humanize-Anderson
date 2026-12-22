import Critical.SpatialRestartCharge
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenPointJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
set_option Elab.async false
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance arcGreenPointJumpSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenPointJumpBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance arcGreenPointJumpVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

local notation "Rk" => A^2*rad k
variable {d} {x : UnitTorus} {z : ℕ → Ω}
namespace Clearing



open Shot

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem inner_point {hk : k ≤ endIndex} {hi : i ≤ k} (_b : d.Clearing hk hi)
    (ha : 512 ≤ A) {g : ℕ} (hg : g ∈ Finset.Ico (ind i) (ind k))
    {a : UnitTorus}
    (he : dist a x ≤ A^2/4*Real.sqrt (radiusTime (Real.log (rad k))) + Real.sqrt (s.grid.t (g+1))) :
    dist a x ≤ 4*(Rk) := by
  have hr := d.fit.pos hk
  have h₁ : rad k ≤ Rk := le_mul_of_one_le_left hr.le (by nlinarith only [ha] : 1 ≤ A^2)
  rw [radiusTime,Real.exp_log hr,Real.sqrt_sq hr.le] at he
  have h₂ : Real.sqrt (s.grid.t (g+1)) ≤ rad k := Real.sqrt_le_iff.mpr ⟨hr.le,
    (s.grid.increasing (Finset.mem_Ico.mp hg).2 (d.restart_level_open hk).le).trans
      (d.restart_front hk).1⟩
  linarith only [he,h₁,h₂,hr]

theorem point_terminal {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (X : TangentV) (g : Regime C N θ)
    (ha : 512 ≤ A) (hu : rad k^2 ≤ A^f * (d.site (hi.trans hk)).S)
    {D γ : ℝ} (hD : 0 < D) (hγ : 0 < γ)
    (hw : ∀ z x, WarmLeg (d.site hk) z x (A/2) D γ) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ind k) →
      ∀ Z : ℝ, b.RawAt X z Z → ∀ x : UnitTorus, ∀ T : ℝ, 0 ≤ T →
      (∀ j ∈ Finset.Ico (ind i) (ind k), ∀ y, dist y x ≤ 4*(Rk) →
        |d.pastRate (hi.trans hk) X j z y| ≤ T) →
      ∀ p : PT, p.2 = x → ‖d.oldDifference hk hi X z p‖ ≤
        2*D^2*(q.setup.M*A^f*((q.setup.loss.K*A)*T))+
          D^2*Real.exp (-(γ*(A/2)^2))*(2*Z) := by
  let c := s.scheduled d.fit d.small hk
  have hS : radiusTime (Real.log (rad k)) ≤ A^f*(d.site (hi.trans hk)).S := by
    rwa [radiusTime,Real.exp_log (d.fit.pos hk)]
  filter_upwards [d.pulse_narrow (hi.trans hk) X g c.bound c.arc
    (b.old.trans b.recent).le hS hD hγ hw] with z hz hsafe Z hZ x T hT hbound p hp
  have hm := hz hsafe p (fun _ => T) (fun _ _ => hT)
    (fun j hj y hy => hbound j hj y (b.inner_point ha hj (by rwa [←hp])))
  change ‖Reading.jump (d.site hk) z
    (d.supplied X (hi.trans hk) (ind k) z-d.force (hi.trans hk) (hi.trans hk) X z) p‖ ≤
    2*D^2*(q.setup.M*A^f*(∑ _j ∈ Finset.Ico (ind i) (ind k), T))+
      D^2*Real.exp (-(γ*(A/2)^2))*‖d.supplied X (hi.trans hk) (ind k) z-
        d.force (hi.trans hk) (hi.trans hk) X z‖ at hm
  have hg := hZ.gap (Finset.mem_Icc.mpr ⟨(b.old.trans b.recent).le,le_rfl⟩)
    (d.supplied_at (hi.trans hk) (hi.trans hk) X)
  rw [oldDifference,← d.supplied_at hk (hi.trans hk) X]
  refine hm.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg q.setup.nonneg (pow_nonneg s.pos.le _)))
    (by positivity)) (mul_le_mul_of_nonneg_left hg (by positivity)))
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr ((Nat.sub_le _ _).trans
    (d.restart_level_open hk).le)).trans s.grid.count) hT

private theorem entry_factor (f n : ℕ) (D γ η A σ Y Z M K u : ℝ) :
    let Q := 2*D^2*M*K*u
    let B := D^2*Real.exp (-(γ*(A/2)^2))
    2*D^2*(M*A^f*((K*A)*(u * monitor A η (σ*Z) (σ*Y+B*(2*(σ*Z))) f n)))+
        B*(2*(σ*Z)) =
    σ * (bill f n Q A * Y + recess f n Q D γ η A * Z) := by
  intro Q B
  dsimp only [Q,B,recess,bill,feed,monitor]
  rw [pow_succ A f]
  ring

def PointWatched (d : Board s w N θ M) {k i : ℕ} (hk : k ≤ endIndex) (hi : i ≤ k)
    (X : TangentV) (x : UnitTorus) (E : Set (ℕ → Ω)) (ρ a₁ a₂ e : ℝ) :=
  ∃ Y : (ℕ → Ω) → ℝ, Allowance W ρ 128 Y a₁ a₂ 0 e ∧
    ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (ind k) → z ∉ E →
      d.DeepVacant hk hi z x → ∀ p : PT, p.2 = x →
        ‖d.oldDifference hk hi X z p‖ ≤ scaling w A (r₀) X * ‖Y z‖

theorem point_charge {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (hd : d.SensorLine) (hs : d.DecisionSignals) (X : TangentV)
    {C₀ : ℝ} (g : Regime C₀ N θ)
    (ha : 512 ≤ A) (hu : rad k^2 ≤ A^f * (d.site (hi.trans hk)).S)
    {D' u : ℝ} (he : 0 ≤ ε) (hb : 0 ≤ u) (hp : FrozenWindow s f n u K η C ε D' κ l)
    (hc : ∀ z ∉ E, Cloud.CompactPast s.grid (fun l => (h₀).frozenMask l z) (ind k) n f A)
    {D γ : ℝ} (hD : 0 < D) (hγ : 0 < γ)
    (hw : ∀ z x, WarmLeg (d.site hk) z x (A/2) D γ)
    (hw' : ∀ z x, WarmLeg b.face z x (A/2) D γ)
    (hr : d.ThermalReserve 256)
    (hf : 4/β^2 ≤ Real.exp A) (hN : 100*Real.log 2 ≤ Real.log N)
    (hg : (s.grid.k:ℝ) ≤ Real.exp A)
    (hm : b.Marked X x ρ a₁ a₂ r₁) :
    let Q := Multiply q m D
    PointWatched d hk hi X x E ρ (bill f n Q A * a₁) (bill f n Q A * a₂)
      (bill f n Q A*r₁ + recess f n Q D γ η A * Real.exp ((historyExponent m+45)*A)) := by
  intro Q
  obtain ⟨Y,hY,hy⟩ := hm
  obtain ⟨Z,hZ,hz⟩ := b.bundled hr X hf hN hg
  have hσ : 0 < (scaling w A (r₀) X) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hA := s.pos
  have hq : 0 ≤ Q := by
    have hh := q.setup.nonneg
    have hh' := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans s.grid.count) hA
    have := responseGain_nonneg m
    unfold Q Multiply
    positivity
  have h₁ : 0 ≤ bill f n Q A := by unfold bill feed; positivity
  have h₂ : 0 ≤ recess f n Q D γ η A := by
    have h₃ : 0 ≤ feed f n Q A := by unfold feed; positivity
    unfold recess
    dsimp only
    positivity
  have h₄ := hY.pulse (hZ.limit (by decide : 128 ≤ 256)) h₁ h₂
  rw [mul_zero] at h₄
  have hcomp := hu.trans (mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_left (d.site (hi.trans hk)).positive.le (by norm_num : (1:ℝ) ≤ 4)).trans
      b.time) (pow_nonneg hA.le _))
  refine ⟨_,h₄,?_⟩
  filter_upwards [hy,hz,d.supply_follows hd (hi.trans hk) X g (d.restart_level_open hk).le,
    b.withheld hd hs X g hD hγ hw',b.point_terminal X g ha hu hD hγ hw]
    with z hY' hZ' hF hW hT hsafe hex hv p hcube
  let V := (scaling w A (r₀) X)*‖Y z‖ + D^2*Real.exp (-(γ*(A/2)^2))*(2*((scaling w A (r₀) X)*‖Z z‖))
  have hV : 0 ≤ V := by unfold V; positivity
  have hshift : ∀ p ∈ probeWindow x (256*(Rk)), ‖Reading.report b.face.positive (b.shifted X z) p‖ ≤ V := by
    intro p hp
    refine (hY' hsafe hv p hp).trans (add_le_add le_rfl ((hW hsafe x hv p hp).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))))
    exact hZ'.gap (Finset.mem_Icc.mpr ⟨b.old.le,b.recent.le⟩)
      (d.supplied_at (hi.trans hk) (hi.trans hk) X)
  have hm : 0 ≤ monitor A η ((scaling w A (r₀) X)*‖Z z‖) V f n := by unfold monitor; positivity
  refine (hT hsafe _ hZ' x _ (mul_nonneg (responseGain_nonneg m) hm)
    (fun _ hj _ hy => b.watch hd hs X ha hcomp he hb hp (hc z hex) hv (hF hsafe) hZ' hV hshift hj hy) p hcube).trans ?_
  exact (le_of_eq (entry_factor f n D γ η A (scaling w A (r₀) X) ‖Y z‖ ‖Z z‖ q.setup.M q.setup.loss.K (responseGain m))).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hσ.le)
end Clearing

end Board
end Gauge
end Critical.Shield.Method.Vary
