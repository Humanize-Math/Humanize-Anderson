import PaperAlignment.ShapeMovedSlice
import PaperAlignment.ShapeMovedQuiet
import PaperAlignment.ShapeMovedDepth
import Critical.TangentSlotNearEstimate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedPulseOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)


namespace Move
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise ContinuousMap
open Board
open Tangent.Even Even.Pieces
variable {k i : ℕ} {K : ℝ}
local notation "endLevel" => Seed.Mesh.firstFace (Gauge.grid (F.pinned r₀)) (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A τ j
local notation "lag" => lattice N A τ (j+1)
local notation "L₁" => annulus N τ
local notation "C₁" => FreeSum.Cell (ord)
local notation "PT" => UnitTorus × UnitTorus
local notation "rₓ" => Tangent.Radii.radius N A τ 0
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "site" => shapeCell board.room board.fit board.small
local instance movedPulseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedPulseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Shot.Thermal Shot.Backheat Room
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Shot
variable {γ t c' price : ℝ} {D : ℕ}

theorem changed (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc) (l : ℕ) (z : ℕ → Ω) :
    changeResponse board X hi hk l z = fedValue board hi X l z - fedValue board hk X l z := by
  change _ = normalization A (rₓ) w.2.1.2.1 X • (shapeMotion board hi X).response l z -
    normalization A (rₓ) w.2.1.2.1 X • (shapeMotion board hk X).response l z
  rw [board.shapeFactor_eq X,changeResponse,Complex.coe_smul,smul_sub]

theorem changed_bound {n : ℕ} (hn : 0 < n)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (hl : l ≤ F.grid.k)
    (h : Full board X n H c) :
    Capped ν₀ n (changeResponse board X hi hk l) (2 * (Real.exp (c*A)*H)) := by
  rw [two_mul]
  have he : changeResponse board X hi hk l = fedValue board hi X l - fedValue board hk X l :=
    funext (changed board hi hk X l)
  rw [he]
  exact (h.2.2 hi l hl).sub (h.2.2 hk l hl) hn.ne'

theorem pulse_broad (hi : i ≤ endIndex) (hk : k ≤ endIndex) (hl : l ≤ F.grid.k)
    (hv : Full board X 256 H c) (hprice : c ≤ price+16)
    (a : Contact (ℕ → Ω) β) (p : PT) (hL : 0 < L)
    (hp : ∀ z x, WarmLeg a z x A L γ) :
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 256 Z (2*Real.exp ((price+16)*A)*H) ∧
      ∀ᵐ z ∂(ν₀).restrict ((stageRoom).safe l),
        ‖pulseChange a 0 (changeResponse board X hi hk l) p z‖ ≤ (L/a.S)^2 * Z z := by
  obtain ⟨Z,hZ,hz⟩ := changed_bound board (by decide : 0 < 256) hi hk hl hv
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv.1) (Real.exp_pos _)
  refine ⟨Z,hZ.mono ?_,?_⟩
  · rw [mul_assoc 2 (Real.exp ((price+16)*A)) H]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hprice (stage).pos.le)) hh) zero_le_two
  filter_upwards [ae_restrict_of_ae hz] with z h
  rw [pulseChange,Pi.zero_apply,sub_zero]
  have hS := a.positive
  have hZ' := (norm_nonneg _).trans h
  refine (norm_inner_le_norm _ _).trans ?_
  have hq := (changeResponse board X hi hk l z).le_opNorm (a.G z (normalPulse a p.2))
  refine (mul_le_mul (hp z p.1).1 (hq.trans (mul_le_mul h (hp z p.2).1
    (norm_nonneg _) hZ')) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem pulse_alignment (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc) (z : ℕ → Ω) :
    force board hi hi X z - force board hi hk X z =
      changeResponse board X hi hk (indices i) z := by
  rw [changed]
  unfold force totalMotion
  exact add_sub_add_left_eq_sub (fedValue board hi X (indices i) z) (fedValue board hk X (indices i) z)
    (inputJet (stageRoom) (rad 0) X (indices i) z)

theorem live_report (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc)
    (p : Ends) (z : ℕ → Ω) :
    let a := board.site hi
    let V := changeResponse board X hi hk (indices i)
    Reading.report a.positive (current board hi hk X z) p =
      Reading.report a.positive (current board hi hi X z) p +
      ((a.S^3:ℝ):ℂ)*pulseChange a 0 V p z := by
  intro a V
  have he (m : ℕ) (hm : m ≤ endIndex) :
      Reading.report a.positive (current board hi hm X z) p =
        Reading.report a.positive (Reading.carry a a (current board hi hk X z)) p +
        Reading.drift a a z (current board hi hk X z) p -
        Reading.jump a z (force board hi hm X z-force board hi hk X z) p := by
    rw [current_eq board hi hm,current_eq board hi hk]
    exact Reading.entry_restart a a z rfl rfl _ _ _ p
  rw [he k hk,he i hi,pulse_alignment board hi hk,sub_self,←pulse_jump]
  simp only [Pi.zero_apply,sub_zero]
  have hz : Reading.jump a z 0 p = 0 := by simp [Reading.jump]
  rw [hz,sub_zero,sub_add_cancel]

theorem live_cost (hi : i ≤ endIndex) (X : Bloc) (p : Ends) :
    Bound (board.pointLaw i) 128
      (fun z => Reading.report (board.site hi).positive (current board hi hi X z) p)
      ((d₀).rows.D i X) := by
  have he : (d₀).sample i X p =
      fun z => Reading.report (board.site hi).positive (current board hi hi X z) p := by
    change (fun z => Reading.report (site i).positive (physicalRow board (upperValue board) i X z) p) = _
    simp only [physicalRow,shapeCell,min_eq_left hi,upperValue_eq board hi X]
    rfl
  have hl : (d₀).law i = board.pointLaw i := by
    change (ν₀).restrict ((stageRoom).safe (indices (min i (endIndex)))) = _
    rw [min_eq_left hi]
    rfl
  rw [←he,←hl]
  refine ⟨((d₀).nonnegative X i hi).1,physical_sample_meas board hi X p,?_⟩
  change _ ≤ ENNReal.ofReal ((d₀).depth i X).toReal
  rw [ENNReal.ofReal_toReal (old_depth board hi X)]
  exact le_iSup (fun t => eLpNorm ((d₀).sample i X t) 128 ((d₀).law i)) p

theorem live_budget (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc) (p : Ends)
    {D' : ℝ} (h : Capped ((ν₀).restrict ((stageRoom).safe (indices i))) 128
      (pulseChange (board.site hi) 0 (changeResponse board X hi hk (indices i)) p)
      (D'/(board.site hi).S^3)) :
    Capped ((ν₀).restrict ((stageRoom).safe (indices i))) 128
      (fun z => Reading.report (board.site hi).positive (current board hi hk X z) p)
      ((d₀).rows.D i X+D') := by
  let a := board.site hi
  have ha := (board.site hi).positive
  obtain ⟨Y,hY,hy⟩ := h
  have h₁ := (live_cost board hi X p).norm.add (hY.scale (a.S^3)) (by decide)
  rw [Real.norm_of_nonneg (pow_nonneg ha.le _),
    mul_div_cancel₀ _ (pow_pos ha 3).ne'] at h₁
  refine ⟨_,h₁,?_⟩
  filter_upwards [hy] with z hyz
  rw [live_report board hi hk X p z]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg ha.le 3)]
  exact mul_le_mul_of_nonneg_left hyz (pow_nonneg ha.le _)

theorem pulse_limited (hs : board.DecisionSignals) (hd : DecisionJets W (ρ₀) m B)
    (hk : k ≤ endIndex) (X : Bloc) (hi : i ≤ k)
    (hl : l < (stage).grid.k) (ht : t ∈ (stage).grid.arc l) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (p : PT) (hg : board.ThermalRadii hk i l D (pulseRadius (stage) l ((stageRoom).contact hl.le ht).S))
    (hγ : 0 < γ) (hL : 0 < L)
    (hp : ∀ z x, WarmLeg ((stageRoom).contact hl.le ht) z x A L γ)
    (hY : Bound ν₀ 128 (fun z => Shot.factor A (rₓ) w.2.1.2.1 X * hitSum board hk X i D p.2 z)
      (A^o*H))
    (hV : Full board X 128 H c)
    (hU : ∀ z, ‖(stageRoom).jointRate (π₀) l z‖ ≤ Real.exp (c'*A))
    {E : Set (ℕ → Ω)} (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*(2*(price+16)*A)))
    {Z : ℝ} (hZ₀ : 0 ≤ Z)
    (ha : ∀ᵐ z ∂(ν₀).restrict ((stageRoom).safe l), z ∉ E →
      let a := (stageRoom).contact hl.le ht
      ‖board.pulseLine a l z p‖ ≤ Z/a.S^3)
    (hv : Full board X 256 H c) (hprice : 0 ≤ price) (hwide : c ≤ price+16)
    (hw : (Shot.factor A (rₓ) w.2.1.2.1 X) ≤ Real.exp (13*A)*H)
    (hc : c*A ≤ γ*A^2) (hc' : c'*A ≤ γ*A^2) (hH : 0 ≤ H) :
    let a := (stageRoom).contact hl.le ht
    Capped ((ν₀).restrict ((stageRoom).safe l)) 128
      (pulseChange a 0 (changeResponse board X (hi.trans hk) hk l) p)
      ((Z+11*L^2)*A^o*H/a.S^3) := by
  intro a
  obtain ⟨_,hs',hn'⟩ := hd (stageRoom) hl.le
  have hu : a.S ≤ 1 := (stageRoom).observation_time hl.le ht
  have hy : ∀ᵐ z ∂ν₀, 0 ≤ Shot.factor A (rₓ) w.2.1.2.1 X*hitSum board hk X i D p.2 z := by
    filter_upwards [slice_bound board hk X i D p.2] with z hz
    exact mul_nonneg (Shot.factor_pos _ _ _ _).le ((norm_nonneg _).trans hz)
  have hS := a.positive
  have hfee : 0 ≤ Z/a.S^3 := by positivity
  obtain ⟨Y,hZ,hz⟩ := pulse_broad board (hi.trans hk) hk hl.le hv hwide a p hL hp
  have hx : 0 ≤ 3*(L/a.S)*((L/a.S)*Real.exp (-(γ*A^2))) := by positivity
  refine (pulse_moment hY (changed_bound board (by decide : 0 < 128) (hi.trans hk) hk hl.le hV) hm he hy ?_
    hZ hz hfee hx (Real.exp_pos (c'*A)).le (sq_nonneg _)).mono
    (pulse_order (by linarith only [(stage).large]) hS hu hH hprice o hc hc')
  filter_upwards [ha,ae_restrict_of_ae hy,ae_restrict_of_ae
    (pulse_silent board hk X hi hl.le ht hn p hg hγ hL hp),
    ae_restrict_mem ((stageRoom).safe_meas hl.le)] with z hz hy' hh ht' he'
  have hg' := hz he'
  rw [← hs'] at ht'
  exact (hh ((stageRoom).frozenSafe_good ht') (hn' _ z)).trans (add_le_add (mul_le_mul_of_nonneg_right hg' hy')
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hU z) hy')) hx))

theorem live_estimate (hs : board.DecisionSignals) (hjets : DecisionJets W (ρ₀) m B)
    (hsafe : board.SafeCost) (hcert : board.Certified) (hw : w ∈ Plate β J A) (hr : board.ShapeRetention)
    (h : Regime C N τ) (hk : k ≤ endIndex) (hi : i ≤ k)
    (hl : indices i < (stage).grid.k)
    (hφ : 2*(ρ₀).radius ≤ A) (hm : m.d.φ.radius ≤ A)
    (hdep : m.dependency ≤ A) (ha : 12 ≤ A) (hM : |M| ≤ A) (hn : (k:ℝ) ≤ A)
    (hA : Price A (4*(o+2)+3) 16)
    (p : PT) (hγ : 0 < γ) (hL : 0 < L)
    (hp : ∀ z x, WarmLeg (board.site (hi.trans hk)) z x A L γ)
    (hV : Full board X 128 H c)
    (hX : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hx : forward (rₓ) w.2.1.2.1 X ≠ 0)
    (hd : ∀ a, i ≤ a → a < k → (d₀).rows.D a X ≤ A^o*H)
    (hU : ∀ z, ‖(stageRoom).jointRate (π₀) (indices i) z‖ ≤ Real.exp (c'*A))
    (hv : Full board X 256 H c) (hprice : 0 ≤ price) (hwide : c ≤ price+16)
    (hc : c*A ≤ γ*A^2) (hc' : c'*A ≤ γ*A^2)
    {E : Set (ℕ → Ω)} (hE : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*(2*(price+16)*A)))
    {Z : ℝ} (hZ₀ : 0 ≤ Z)
    (hz : ∀ᵐ z ∂(ν₀).restrict ((stageRoom).safe (indices i)), z ∉ E →
      let a := board.site (hi.trans hk)
      ‖board.pulseLine a (indices i) z p‖ ≤ Z/a.S^3) :
    Capped ((ν₀).restrict ((stageRoom).safe (indices i))) 128
      (fun z => Reading.report (board.site (hi.trans hk)).positive
        (current board (hi.trans hk) hk X z) p)
      ((d₀).rows.D i X + (Z+11*L^2)*A^(pausePower o)*H) := by
  let a := board.site (hi.trans hk)
  have hY := charged_hits board hr hsafe hk hw hn hcert hM hA hX hx hd p.2
  have ht := ((stage).scheduled board.fit board.small (hi.trans hk)).arc
  have htime : a.S = (rad i)^2 := by
    change RealAxis.HeatSymbol.time (-Real.log (rad i)) = _
    rw [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (board.fit.pos (hi.trans hk))]
  have hg := board.pulse_radii (r:=o) h hk hi hw hn hl.le hφ hm hdep ha
    (S:=a.S) ((stage).grid.onArc hl.le ht).before
    (htime.trans_le (le_mul_of_one_le_left (sq_nonneg _)
      (one_le_pow₀ (by linarith only [ha]))))
  have h₁ : 1 ≤ (⌊A⌋₊:ℝ) := by exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith : 1 ≤ A)
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  exact live_budget board (hi.trans hk) hk X p (pulse_limited board hs hjets hk X hi hl ht h₁ p hg
    hγ hL hp hY hV hU hE he hZ₀ hz hv hprice hwide ((balancing_norm (stage).pos.le hx).trans hX) hc hc' hH)



end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end