import PaperAlignment.ShapeDriftRelay
import Critical.TangentSlotPulseNarrow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeDriftMonitorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 245000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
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
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeDriftMonitorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeDriftMonitorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
local notation "Dᵣ" => UnitTorusDomain
local notation "Z₀" => (ℕ → Ω)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "R₀" => sensorRadius (F₀.pinned rₛ) l
open Shot.Thermal Shot Cubic.Warm
open scoped ComplexConjugate
variable {t : ℝ} {e r : ℕ}

local notation "d₀" => shapeSensor d.room d.fit d.small (upperValue d)
local notation "charge₀" => Tangent.Match.ShapeSolve.Sensor.rows (d₀)
local notation "s₀" => (F₀.pinned rₛ)
local notation "zone" => Room.safe (h₀) (ind k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)

open Alarm.OffBall.Collar Outer.Residual
def driftPastRate (hi : i ≤ endIndex) (X : TangentV) (k : ℕ) (z : Z₀) :=
  (h₀).maskRate k z (arcDirectionAt (r₀) w.2.1.2.1 X) (totalMotion d hi X k z)

theorem driftPast_sum (hi : i ≤ endIndex) (X : TangentV) (h : Regime C N θ)
    (hl : l ≤ F₀.grid.k) (hil : ind i ≤ l) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe l →
      totalMotion d hi X l z - totalMotion d hi X (ind i) z =
        ∑ k ∈ Finset.Ico (ind i) l, (s₀).update k (d.driftPastRate hi X k z) := by
  let motion := shapeMotion d hi X
  have ha : 1 ≤ A := d.fit.positive.le.trans d.fit.low
  have hu : Shot.Propagates (h₀) 0 motion.response (ind i) l := by
    refine (h₀).propagates _ _ _ _ d.room hl ?_
    intro r hr
    apply motion.silent ha
    intro k _
    exact Nat.lt_succ.mpr ((d.level_le hi k.1.1.1.isLt.le h).trans (Finset.mem_Ico.mp hr).1)
  have he := (h₀).shape_follows hl hu (arcDirectionAt (r₀) w.2.1.2.1 X)
    ((h₀).shapeJet φ ψ (arcDirectionAt (r₀) w.2.1.2.1 X) X.1) (normalization A (r₀) w.2.1.2.1 X)
  filter_upwards [(ae_restrict_iff' ((h₀).safe_meas hl)).mp he] with z hz hs
  exact (h₀).charges z (arcDirectionAt (r₀) w.2.1.2.1 X) (totalMotion d hi X · z) (hz hs) hil le_rfl
theorem driftSupply_follows (hi : i ≤ endIndex) (X : TangentV) (g : Regime C N θ)
    {l : ℕ} (hl : l ≤ (s₀).grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe l → (h₀).FrozenFollows z
      (arcDirectionAt (r₀) w.2.1.2.1 X) (fun k => totalMotion d hi X k z) (ind i) l :=
  (ae_restrict_iff' ((h₀).safe_meas hl)).mp
    (d.shapeEvolution (i:=ind i) (l:=l) hi X hl le_rfl (fun a ha => d.level_le hi ha.le g))


theorem driftPulse_sum_narrow (hi : i ≤ endIndex) (X : TangentV) (z : Z₀)
    (hl : l ≤ (F₀.pinned rₛ).grid.k) {S : ℝ} (hs : 0 < S)
    (hu : S ≤ A^o*(d.site hi).S) (x : UnitTorus) (Y : ℕ → ℝ)
    (hY : ∀ k ∈ Finset.Ico (ind i) l, 0 ≤ Y k)
    (hQ : ∀ k ∈ Finset.Ico (ind i) l, ∀ a,
      dist a x ≤ (A/2)^2*Real.sqrt S + Real.sqrt ((F₀.pinned rₛ).grid.t (k+1)) → |d.driftPastRate hi X k z a| ≤ Y k)
    (u : UnitTorusDomain) (hu' : Screen.Supported u (testing ((A/2)^2*Real.sqrt S) x)) :
    ‖(∑ k ∈ Finset.Ico (ind i) l, (F₀.pinned rₛ).update k (d.driftPastRate hi X k z)) (u:H₀)‖ ≤
      (q.setup.M*A^o*(∑ k ∈ Finset.Ico (ind i) l, Y k))/S*‖(u:H₀)‖ := by
  rw [ContinuousLinearMap.sum_apply,mul_div_right_comm,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hx := hu.trans (mul_le_mul_of_nonneg_left
    (d.site_earlier hi (Finset.mem_Ico.mp hk).1 ((Finset.mem_Ico.mp hk).2.trans_le hl))
    (pow_nonneg (F₀.pinned rₛ).pos.le o))
  have hx' : Shot.priceAt (F₀.pinned rₛ) k ≤ q.setup.M*A^o / S := by
    rw [Shot.priceAt,div_le_div_iff₀ ((F₀.pinned rₛ).grid.pos _) hs,mul_assoc]
    exact mul_le_mul_of_nonneg_left hx q.setup.nonneg
  exact (applied_update k _ (hY k hk) u hu' (hQ k hk)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx' (hY k hk)) (norm_nonneg _))

theorem driftPulse_narrow (hi : i ≤ endIndex) (X : TangentV) (h : Regime C N θ)
    (hl : l ≤ (F₀.pinned rₛ).grid.k) {t : ℝ} (ht : t ∈ (F₀.pinned rₛ).grid.arc l)
    (hil : ind i ≤ l) (hu : radiusTime t ≤ A^o*(d.site hi).S)
    {D γ : ℝ} (hd : 0 < D) (hγ : 0 < γ)
    (hw : ∀ z x, WarmLeg ((h₀).contact hl ht) z x (A/2) D γ) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe l → ∀ (p : PT) (Y : ℕ → ℝ),
    (∀ k ∈ Finset.Ico (ind i) l, 0 ≤ Y k) →
    (∀ k ∈ Finset.Ico (ind i) l, ∀ a,
      dist a p.2 ≤ A^2/4*Real.sqrt (radiusTime t) + Real.sqrt ((F₀.pinned rₛ).grid.t (k+1)) → |d.driftPastRate hi X k z a| ≤ Y k) →
    let a := (h₀).contact hl ht
    let T := totalMotion d hi X l z-Move.force d hi hi X z
    ‖Reading.jump a z T p‖ ≤
      2*D^2*(q.setup.M*A^o*(∑ k ∈ Finset.Ico (ind i) l, Y k))+
        D^2*Real.exp (-(γ*(A/2)^2))*‖T‖ := by
  filter_upwards [d.driftPast_sum hi X h hl hil] with z hz
  intro hs p Y hY hQ a T
  have hS : a.S = radiusTime t := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hn := mul_nonneg (mul_nonneg q.setup.nonneg (pow_nonneg (F₀.pinned rₛ).pos.le o))
    (Finset.sum_nonneg hY)
  have he := pulse_estimate a z p (Move.force d hi hi X) (totalMotion d hi X l) hd hγ hn
    ((h₀).observation_time hl ht) (hw z p.1) (hw z p.2)
  change ‖Reading.jump a z (totalMotion d hi X l z-Move.force d hi hi X z) p‖ ≤ _
  rw [pulse_jump,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg a.positive.le 3),
    mul_comm,←le_div_iff₀ (pow_pos a.positive 3)]
  refine he ?_
  intro u hu'
  change ‖(totalMotion d hi X l z - totalMotion d hi X (ind i) z) (u : H₀)‖ ≤ _
  rw [hz hs]
  rw [← hS,show A^2/4=(A/2)^2 by ring] at hQ
  exact d.driftPulse_sum_narrow hi X z hl a.positive (hS.trans_le hu) p.2 Y hY hQ u hu'

variable {d}
theorem Clearing.driftDormant {hk : k ≤ endIndex} {hi : i ≤ k} {x : UnitTorus} {z : ℕ → Ω}
    (b : d.Clearing hk hi) (hd : d.SensorLine)
    (hs : d.DecisionSignals) (hv : d.DeepVacant hk hi z x)
    {g : ℕ} (hg : g ∈ Finset.Ico (ind i) (ind k))
    (ht : (F₀.pinned rₛ).grid.t (g+1) < A*(F₀.pinned rₛ).grid.t (b.cut+1))
    (X : TangentV) (y : UnitTorus) (hy : dist y x ≤ 300*(A^2*rad k)) :
    d.driftPastRate (hi.trans hk) X g z y = 0 := by
  have hg' := (Finset.mem_Ico.mp hg).2.trans (d.restart_level_open hk)
  rw [driftPastRate,hd.rate _ hg']
  exact (h₀).frozen_inactive g z _ _ y (by rw [← hs.mask hg' z]; exact b.early hv hg ht y hy)

local notation "Rk" => A^2*rad k
variable {x : UnitTorus} {z : ℕ → Ω}
namespace Clearing
theorem driftMonitor_bound {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (hd : d.SensorLine) (hs : d.DecisionSignals) (X : TangentV)
    (ha : 512 ≤ A) (hu : rad k^2 ≤ A^f * (F₀.pinned rₛ).grid.t (b.cut+1))
    {D' u Z : ℝ} (he : 0 ≤ ε) (hb : 0 ≤ u) (hp : FrozenWindow (F₀.pinned rₛ) f n u K η C ε D' κ l)
    (hc : Cloud.CompactPast (F₀.pinned rₛ).grid (fun l => (h₀).frozenMask l z) (ind k) n f A)
    (hv : d.DeepVacant hk hi z x)
    (hF : (h₀).FrozenFollows z (arcDirectionAt (r₀) w.2.1.2.1 X)
      (fun j => totalMotion d (hi.trans hk) X j z) (ind i) (ind k))
    (hZ : b.driftRawAt X z Z) {D : ℝ} (hD : 0 ≤ D)
    (hT : ∀ p ∈ probeWindow x (256*(Rk)), ‖Reading.report b.face.positive (b.driftShifted X z) p‖ ≤ D)
    {g : ℕ} (hg : g < ind k) (ht : A*(F₀.pinned rₛ).grid.t (b.cut+1) ≤ (F₀.pinned rₛ).grid.t (g+1))
    {y : UnitTorus} (hy : dist y x ≤ 8*(Rk)) :
    ‖(h₀).frozenVectorRate g z (arcDirectionAt (r₀) w.2.1.2.1 X)
      (totalMotion d (hi.trans hk) X g z) y‖ ≤ monitor A η Z D f n := by
  have ht' := ((F₀.pinned rₛ).grid.increasing hg (d.restart_level_open hk).le).trans (d.restart_front hk).1
  have hh := (h₀).frozen_cascade (hg.trans (d.restart_level_open hk)) (b.strict ht)
    z (arcDirectionAt (r₀) w.2.1.2.1 X) (fun j => totalMotion d (hi.trans hk) X j z)
    he hb hp hg.le ht (ht'.trans hu) hc y (b.inner hs hv hg hy)
    (fun j hj => hF j (Finset.Ico_subset_Ico b.old.le hg.le hj))
    (fun j hj => hZ.2.2 j (Finset.Icc_subset_Icc b.old.le hg.le hj))
  dsimp only at hh
  rw [← hd.contact b.cut b.open_cut] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add
    (b.lamp ha hu hg hy hD hT) (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le))
    (pow_nonneg (pow_nonneg (F₀.pinned rₛ).pos.le _) _))
  change ‖kinetic ((forward (r₀) w.2.1.2.1) X).2.1‖ + ‖b.driftShifted X z‖ + 2*Z ≤ 4*Z
  linarith only [hZ.1,hZ.2.1]
theorem driftWatch {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (hd : d.SensorLine) (hs : d.DecisionSignals) (X : TangentV)
    (ha : 512 ≤ A) (hu : rad k^2 ≤ A^f * (F₀.pinned rₛ).grid.t (b.cut+1))
    {D' u Z : ℝ} (he : 0 ≤ ε) (hb : 0 ≤ u) (hp : FrozenWindow (F₀.pinned rₛ) f n u K η C ε D' κ l)
    (hc : Cloud.CompactPast (F₀.pinned rₛ).grid (fun l => (h₀).frozenMask l z) (ind k) n f A)
    (hv : d.DeepVacant hk hi z x)
    (hF : (h₀).FrozenFollows z (arcDirectionAt (r₀) w.2.1.2.1 X)
      (fun j => totalMotion d (hi.trans hk) X j z) (ind i) (ind k))
    (hZ : b.driftRawAt X z Z) {D : ℝ} (hD : 0 ≤ D)
    (hT : ∀ p ∈ probeWindow x (256*(Rk)), ‖Reading.report b.face.positive (b.driftShifted X z) p‖ ≤ D)
    {g : ℕ} (hg : g ∈ Finset.Ico (ind i) (ind k)) {a : UnitTorus} (hy : dist a x ≤ 4*(Rk)) :
    |d.driftPastRate (hi.trans hk) X g z a| ≤ responseGain m * monitor A η Z D f n := by
  have hr := d.fit.pos hk
  have hA := (F₀.pinned rₛ).pos
  have h₁ : rad k ≤ Rk := le_mul_of_one_le_left hr.le (by nlinarith only [ha] : 1 ≤ A^2)
  have h₂ : 0 ≤ Z := (norm_nonneg _).trans hZ.1
  have hn : 0 ≤ monitor A η Z D f n := by unfold monitor; positivity
  rcases lt_or_ge ((F₀.pinned rₛ).grid.t (g+1)) (A*(F₀.pinned rₛ).grid.t (b.cut+1)) with ht|ht
  · rw [b.driftDormant hd hs hv hg ht X a (by linarith only [hy,h₁,hr]),abs_zero]
    exact mul_nonneg (responseGain_nonneg _) hn
  · have hg' := (Finset.mem_Ico.mp hg).2
    rw [driftPastRate,hd.rate g (hg'.trans (d.restart_level_open hk))]
    refine (h₀).frozen_local_sensor z _ _ hn a fun y h => ?_
    exact b.driftMonitor_bound hd hs X ha hu he hb hp hc hv hF hZ hD hT hg' ht (by
      linarith only [dist_triangle y a x,hy,h,d.front_radius hk hg',h₁,hr])
/-- In a gap the preliminary move from the slot to its selected right face
has no local derivative of the mask. Only the heat tail remains. -/
theorem driftWithheld {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi) (hd : d.SensorLine) (hs : d.DecisionSignals) (X : TangentV)
    (g : Regime C N θ) {D γ : ℝ} (hD : 0 < D) (hγ : 0 < γ)
    (hw : ∀ z x, WarmLeg b.face z x (A/2) D γ) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ind k) →
      ∀ x : UnitTorus, d.DeepVacant hk hi z x →
        ∀ p ∈ probeWindow x (256*(Rk)),
        let U := totalMotion d (hi.trans hk) X b.cut z-Move.force d (hi.trans hk) (hi.trans hk) X z
        ‖Reading.jump b.face z U p‖ ≤ D^2*Real.exp (-(γ*(A/2)^2))*‖U‖ := by
  have ha : 8 ≤ A := by linarith only [(F₀.pinned rₛ).large]
  have hS : radiusTime ((F₀.pinned rₛ).grid.logPoint (b.cut+1)) ≤ A^1*(d.site (hi.trans hk)).S := by
    rw [b.time_identity,pow_one]
    exact b.upper.trans (mul_le_mul_of_nonneg_right ha (d.site (hi.trans hk)).positive.le)
  filter_upwards [d.driftPulse_narrow (hi.trans hk) X g b.open_cut.le ((F₀.pinned rₛ).grid.arc_right b.cut)
    b.old.le hS hD hγ hw] with z hz hsafe x hv p hp
  have hu := hz (restart_safer (h₀) b.recent.le hsafe) p (fun _ => 0) (fun _ _ => le_rfl)
  have he : ∀ j ∈ Finset.Ico (ind i) b.cut, ∀ a,
      dist a p.2 ≤ A^2/4*Real.sqrt (radiusTime ((F₀.pinned rₛ).grid.logPoint (b.cut+1))) +
        Real.sqrt ((F₀.pinned rₛ).grid.t (j+1)) → |d.driftPastRate (hi.trans hk) X j z a| ≤ 0 := by
    rw [b.time_identity]
    intro j hj a h
    obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hj
    have hc := (F₀.pinned rₛ).grid.increasing (Nat.succ_le_succ hh.le) b.open_cut
    have ht := hc.trans_lt (lt_mul_of_one_lt_left ((F₀.pinned rₛ).grid.pos _) (by linarith only [ha] : 1 < A))
    rw [b.driftDormant hd hs hv (Finset.mem_Ico.mpr ⟨hl,hh.trans b.recent⟩) ht X a ?_,abs_zero]
    have h₁ := front_radius (d:=d) hk b.recent
    have h₂ := front_radius (d:=d) hk (hh.trans b.recent)
    have h₃ : rad k ≤ Rk := le_mul_of_one_le_left (d.fit.pos hk).le
      (by nlinarith only [ha] : 1 ≤ A^2)
    linarith only [dist_triangle a p.2 x,h,h₂,Metric.mem_ball.mp hp.2,
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg A),h₃,(d.fit.pos hk)]
  simpa only [Finset.sum_const_zero,mul_zero,zero_add] using hu he

end Clearing

end Board
end Gauge
end Critical.Shield.Method.Vary
end
