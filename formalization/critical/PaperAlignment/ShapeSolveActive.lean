import PaperAlignment.ShapeMovedFull
import PaperAlignment.ShapeSolveGates
import PaperAlignment.ShapeMovedSlice
import Critical.TangentThermalSlotPrices
import Critical.TangentThermalGateView
import PaperAlignment.ShapeSolveCharge
import PaperAlignment.ShapeSolveReserve
import Critical.TangentThermalPreapplied
import PaperAlignment.ShapeSolveInner
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveActiveOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

open Board
variable {k : ℕ}

variable {i l : ℕ} {γ : ℝ}
open Even.Pieces Room
local notation "cost₀" => m.cost (Gauge.grid (stage)) (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solveActiveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveActiveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {o n r : ℕ} {L : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
local notation "PT" => UnitTorus × UnitTorus
open Move
theorem active_changed (X : Bloc) (hi : i ≤ endIndex) (hj : j ≤ endIndex) (l : ℕ) (z : Z₀) :
    Move.changeResponse board X hi hj l z = fedValue board hi X l z - fedValue board hj X l z := by
  change _ = normalization A (rad 0) w.2.1.2.1 X • (shapeMotion board hi X).response l z -
    normalization A (rad 0) w.2.1.2.1 X • (shapeMotion board hj X).response l z
  rw [board.shapeFactor_eq X,Move.changeResponse,Complex.coe_smul,smul_sub]

theorem active_magnitude (hi : i ≤ endIndex) (hk : k ≤ endIndex) (hl : l ≤ F.grid.k)
    (h : Move.Full board X 128 H c) :
    Capped ν₀ 128 (Move.changeResponse board X hi hk l) (2 * (Real.exp (c*A)*H)) := by
  rw [two_mul]
  have he : Move.changeResponse board X hi hk l = fedValue board hi X l - fedValue board hk X l :=
    funext (active_changed board X hi hk l)
  rw [he]
  exact (h.2.2 hi l hl).sub (h.2.2 hk l hl) (by decide)


def GateActive (n r : ℕ) (X : Bloc) (hj : j+1 < endIndex) (H : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices (j+1)) (indices (j+2)), ∀ b, ∀ hx : b ∈ F.grid.arc l,
      b ∈ Set.Icc (rtime (j+1)) (rtime (j+2)) →
      let h₁ := hl.2.trans ((stage).scheduled board.fit board.small hj).bound
      let a := (stageRoom).contact h₁ hx
      ∀ p : Ends, ∀ i, ∀ hi : i ≤ j, j ≤ i+2*n*r →
        let hi' : i ≤ endIndex := hi.trans (by omega)
        Capped ((ν₀).restrict ((stageRoom).safe l)) 16
          (Shot.changeJet a 0 (Move.changeResponse board X hi' (lagged hj) l) p)
          (Real.exp (A/4000)*H/(radiusTime b)^3/2)

theorem active_read (X : Bloc) (hi : i ≤ endIndex) (hj : j ≤ endIndex)
    (l : ℕ) (z : Z₀) (a : Contact (ℕ → Ω) β) (p : Ends) :
    Shot.changeJet a (totalMotion board hi X (indices i)) (totalMotion board hj X l) p z =
      Shot.changeJet a (totalMotion board hi X (indices i)) (totalMotion board hi X l) p z -
      Shot.changeJet a 0 (Move.changeResponse board X hi hj l) p z := by
  let V := totalMotion board hi X (indices i) z
  have he : totalMotion board hj X l z - V =
      totalMotion board hi X l z - V - Move.changeResponse board X hi hj l z := by
    rw [active_changed]
    unfold totalMotion
    abel
  rw [Shot.changeJet,he,ContinuousLinearMap.sub_apply,inner_sub_right]
  simp only [Shot.changeJet,Pi.zero_apply,sub_zero]
  rfl

open scoped ComplexConjugate
variable {t c' : ℝ} {D : ℕ}
theorem active_remainder {D : ℕ} (hk : k ≤ endIndex) (X : Bloc) (hi : i ≤ k)
    (hl : l ≤ (stage).grid.k) (hn : 1 ≤ (⌊A⌋₊:ℝ)) (p : Ends)
    (hg : board.ThermalRadii hk i l D (nullRadius (stage) l)) :
    ∀ᵐ z ∂ν₀, (stageRoom).frozenGood l z → ∀ f g : Dᵣ,
      Screen.Supported f (testing (Room.saved (s:=stage) l) p.1) →
      Screen.Supported g (testing (Room.saved (s:=stage) l) p.2) →
      ⟪(f:H₀),(stageRoom).frozenNoise (π₀) l z (Move.heatRemainder board hk hi X D p.2 z) (g:H₀)⟫_ℂ = 0 := by
  have hr : Real.sqrt ((stage).grid.t l) ≤ Room.saved (s:=stage) l :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (hn.trans (Nat.floor_le (stage).pos.le)))
  filter_upwards [Move.spot_remainder board hk X hi hg p.2, (stageRoom).muted_noise (π₀) hl hn,
    (stageRoom).telescope_noise (π₀) hl] with z hz ht ht'
  intro hs f g hf hh
  let u := Move.heatRemainder board hk hi X D p.2 z
  exact silent_cross hl hr (ht hs u p.2 _ hz) _ (fun j => (stageRoom).incidence (π₀) j z u)
    (ht' hs u l le_rfl) hf hh


theorem active_point (hk : k ≤ endIndex) (X : Bloc) (hi : i ≤ k)
    (hl : l ≤ (stage).grid.k) (ht : t ∈ (stage).grid.arc l) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (p : Ends) (hg : board.ThermalRadii hk i l D (nullRadius (stage) l))
    (hγ : 0 ≤ γ) (hp : (stageRoom).Port hl ht γ) :
    ∀ᵐ z ∂ν₀, (stageRoom).frozenGood l z →
      (stageRoom).frozenNoise (π₀) l z = (stageRoom).jointRate (π₀) l z →
      let a := (stageRoom).contact hl ht
      let V := Move.changeResponse board X (hi.trans hk) hk l
      let U := (stageRoom).jointRate (π₀) l z
      let H := Shot.factor A (rad 0) w.2.1.2.1 X*Move.hitSum board hk X i D p.2 z
      ‖Shot.changeJet a 0 V p z‖ ≤ ‖board.heatLine a l z p‖*H +
        3*gateError A γ*(‖V z‖+‖U‖*H) := by
  filter_upwards [active_remainder board hk X hi hl hn p hg, Move.slice_bound board hk X i D p.2] with z hz he
  intro hs hm a V U H
  let σ := Shot.factor A (rad 0) w.2.1.2.1 X
  have hσ : 0 ≤ σ := (Shot.factor_pos _ _ _ _).le
  let e := Move.heatSlice board hk X i D p.2 z
  obtain ⟨f,hf,hf'⟩ := hp.tail z p.1
  obtain ⟨g,hg,hg'⟩ := hp.tail z p.2
  have hx : ⟪(f:H₀),(V z+(σ:ℂ) • U e) (g:H₀)⟫_ℂ = 0 := by
    have hu := hz hs f g hf hg
    rw [hm] at hu
    unfold V σ U e
    erw [Move.split_response board hk X hi l D p.2 z]
    erw [ContinuousLinearMap.smul_apply,inner_smul_right,hu,mul_zero]
  have hL : Real.exp A^7*Real.exp (-(γ*A^2)) ≤ Real.exp A^7 :=
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hb := silent_total_fee (L:=Real.exp A^7) (E:=Real.exp A^7*Real.exp (-(γ*A^2)))
    (by positivity) (by positivity) hL (hp.bounded z p.1)
    (hp.bounded z p.2) hf' hg' σ (V z) (U e) hσ hx
  rw [Shot.changeJet,Pi.zero_apply,sub_zero]
  refine hb.trans (add_le_add ?_ ?_)
  · change σ*‖board.heatLine a l z p e‖ ≤ _
    exact (mul_le_mul_of_nonneg_left (((board.heatLine a l z p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hσ).trans_eq
        (by unfold H σ;ring)
  have he' : σ*‖U e‖ ≤ ‖U‖*H :=
    (mul_le_mul_of_nonneg_left ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hσ).trans_eq
      (by unfold H σ;ring)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl ‖V z‖) he')
    (show 0 ≤ 3*Real.exp A^7*(Real.exp A^7*Real.exp (-(γ*A^2))) by positivity)).trans_eq
      (by unfold gateError;ring)

theorem active_change (hk : k ≤ endIndex) (X : Bloc) (hi : i ≤ k)
    (hl : l ≤ (stage).grid.k) (ht : t ∈ (stage).grid.arc l) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (p : Ends) (hg : board.ThermalRadii hk i l D (nullRadius (stage) l))
    (hγ : 0 ≤ γ) (hp : (stageRoom).Port hl ht γ)
    (hY : Bound ν₀ 128 (fun z => Shot.factor A (rad 0) w.2.1.2.1 X * Move.hitSum board hk X i D p.2 z)
      (A^o*H))
    (hV : Move.Full board X 128 H c)
    (hU : ∀ z, ‖(stageRoom).jointRate (π₀) l z‖ ≤ Real.exp (c'*A))
    {E : Set (ℕ → Ω)} (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-128*((|c|+16)*A)))
    (ha : ∀ᵐ z ∂(ν₀).restrict ((stageRoom).safe l), z ∉ E →
      (stageRoom).frozenGood l z ∧ (stageRoom).frozenNoise (π₀) l z = (stageRoom).jointRate (π₀) l z ∧
      (stageRoom).EnergyBound (π₀) l (silentSize A) z ∧
      HeatCharge ((stageRoom).contact hl ht) z (stage).startTime A (silentSize A) heatConst) :
    Capped ((ν₀).restrict ((stageRoom).safe l)) 16
      (Shot.changeJet ((stageRoom).contact hl ht) 0 (Move.changeResponse board X (hi.trans hk) hk l) p)
      (linePrice q l (silentSize A) (silentSize A)/(radiusTime t)^3*(A^o*H) +
        3*gateError A γ * (2*(Real.exp (c*A)*H) + Real.exp (c'*A)*(A^o*H)) +
        Real.exp A^14*(2*(Real.exp (c*A)*H)*Real.exp (-(7*((|c|+16)*A))))) := by
  let a := (stageRoom).contact hl ht
  have hS : a.S = radiusTime t := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have h₁ : (stage).grid.t l ≤ a.S := ((stage).grid.onArc hl ht).before
  have hu : a.S ≤ 1 := (stageRoom).observation_time hl ht
  have hc : 1 ≤ silentSize A := Real.one_le_exp_iff.mpr (by have := (stage).pos;positivity)
  have hy : ∀ᵐ z ∂ν₀, 0 ≤ Shot.factor A (rad 0) w.2.1.2.1 X*Move.hitSum board hk X i D p.2 z := by
    filter_upwards [Move.slice_bound board hk X i D p.2] with z hz
    exact mul_nonneg (Shot.factor_pos _ _ _ _).le ((norm_nonneg _).trans hz)
  have hx : 0 ≤ 3*gateError A γ := mul_nonneg (by norm_num) (gateError_nonneg _ _)
  have hL : 0 ≤ linePrice q l (silentSize A) (silentSize A)/(radiusTime t)^3 := by
    have hβ := q.beta
    have hM := q.setup.nonneg
    have hK := heat_const_nonneg
    have hP := Alarm.Mass.pos t
    unfold linePrice silentSize
    positivity
  refine silent_moment hY (active_magnitude board (hi.trans hk) hk hl hV) hm he hy ?_
    (fun z => board.rough_change hl ht hp _ z p) hL hx (Real.exp_pos _).le (by positivity)
  filter_upwards [ha,ae_restrict_of_ae hy,ae_restrict_of_ae
    (active_point board hk X hi hl ht hn p hg hγ hp)] with z hz hy' hh he'
  obtain ⟨hF,hR,hE,hC⟩ := hz he'
  have hg' := board.heat_line_bound a p z hE hl (Nat.floor_le (stage).pos.le) hn h₁ hu hc
    (zero_le_one.trans hc) hC hR
  rw [hS] at hg'
  exact (hh hF hR).trans (add_le_add (mul_le_mul_of_nonneg_right hg' hy')
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hU z) hy')) hx))

theorem active_entry_price (hs : board.SafeCost) (hc : board.Certified) (hw : w ∈ Plate β J A)
    (hr : board.ShapeRetention) (hh : Regime C N τ)
    (hj : j+2 ≤ endIndex) (hi : i ≤ j) (hi' : j ≤ i+r)
    (hl : l ≤ (stage).grid.k) (ht : t ∈ (stage).grid.arc l)
    (hu : t ∈ Icc (rtime (j+1)) (rtime (j+2))) (p : Ends)
    (hφ : 2*(blend).radius ≤ A) (hm : m.d.φ.radius ≤ A)
    (hdep : m.dependency ≤ A) (ha : 12 ≤ A) (hM : |M| ≤ A) (hn : (j:ℝ) ≤ A)
    (hA : Price A (4*(r+2)+3) 16)
    (hγ : 0 ≤ γ) (hp : (stageRoom).Port hl ht γ)
    (hV : Move.Full board X 128 H c) (hx : forward (rad 0) w.2.1.2.1 X ≠ 0)
    (hX : ‖forward (rad 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H) (hH : 0 ≤ H)
    (hd : ∀ a, i ≤ a → a < j → (d₀).rows.D a X ≤ A^(r+1)*H)
    (hU : ∀ z, ‖(stageRoom).jointRate (π₀) l z‖ ≤ Real.exp (L*A))
    (hE : board.ActiveCharge c hl ht) (hK : EntryCost q (slotPower r) A c L γ) :
    let hk : j ≤ endIndex := by omega
    let V := Move.changeResponse board X (hi.trans hk) hk l
    Capped ((ν₀).restrict ((stageRoom).safe l)) 16
      (Shot.changeJet ((stageRoom).contact hl ht) 0 V p) (Real.exp (A/4000)*H/(radiusTime t)^3/2) := by
  intro hk V
  have ht' := (stageRoom).observation_time hl ht
  have ht'' : radiusTime t ≤ 1 := ((stageRoom).true_arc_time hl ht).symm.le.trans ht'
  have hS := Alarm.Mass.pos t
  obtain ⟨E,hE,he,h⟩ := hE
  have hY := Move.charged_hits board hr hs hk hw hn hc hM hA hX hx hd p.2
  have hg := board.thermal_radii hh hj hi hi' hw hn hl hφ hm hdep ha hu ht
  have h₁ : 1 ≤ (⌊A⌋₊:ℝ) := by exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith : 1 ≤ A)
  exact (active_change board hk X hi hl ht h₁ p hg hγ hp hY hV hU hE he h).mono
    (hK ((Nat.cast_le.mpr hl).trans (stage).grid.count) hS ht'' hH)


end ShapeGauges
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveActivationOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

open Board
variable {k : ℕ}

variable {i l : ℕ} {γ : ℝ}
open Even.Pieces Room
local notation "cost₀" => m.cost (Gauge.grid (stage)) (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solveActivationSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveActivationBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {o n r : ℕ} {L : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
local notation "PT" => UnitTorus × UnitTorus
open Move
theorem activation (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hh : 103 < m.H) (n r : ℕ) (τ M : ℝ) :
    ∀ᶠ A in atTop, ∀ {C J : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape}
      (board : Board (F.pinned r₀) w A τ M), board.Certified → board.SafeCost →
      w ∈ Plate β J A → board.ArcPrices (historyExponent m+52) →
      ∀ (h : Regime C A τ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*A ≤ 64)
      (x X : Bloc) {j : ℕ} (hj : j+1 < Tangent.Radii.count A A τ),
      let z := h.geometry board.fit hg hq
      let p := z.budget h.ready
      let H := rowNeed board p z.size x X (j+1)
      0 ≤ H → ‖forward (Tangent.Radii.radius A A τ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      GateActive board n r X hj H := by
  let c := historyExponent m+52
  let L := historyExponent m+16
  obtain ⟨γ,hγ,hy⟩ := Room.open_port q
  filter_upwards [shape_switch_ready W φ ψ m B,hy,silent_costs q (slotPower (2*n*r)) hγ c L,
    shape_coord_small (W:=W) (B:=B) φ ψ m,eventual_price (4*(2*n*r+2)+3) 16,
    eventually_ge_atTop (800:ℝ),count_length τ,shapeRetention W φ ψ m B hh,Move.full_moments W φ ψ m B hh,
    eventually_ge_atTop (2*(segment φ ψ 0 ⟨le_rfl,zero_le_one⟩).radius),
    eventually_ge_atTop m.d.φ.radius,eventually_ge_atTop m.dependency,eventually_ge_atTop |M|]
    with A hstep hport hK hcoord hA hn hlen hr hu hφ hm hd hM
  intro C J w F r₀ d hc hs hP hE h hg hq x X k hj z p H hH hX
  have hw : d.room.self_of_nhds.data.g ≤ 1 := by
    refine (values d.room.self_of_nhds.pos w.2.1 d.room.self_of_nhds.inside).2.1.trans_le ?_
    exact (h.weak hg hq).trans (Real.rpow_le_one_of_one_le_of_nonpos h.ready.large (by norm_num))
  have hl : A/2 ≤ -w.1 := by linarith only [hP.1,(F.pinned r₀).pos]
  have hV := (hu d hl hw hX).1
  intro l hl' t ht ht' h₁ a' p' i hi hi' hi''
  by_cases hev : forward (Tangent.Radii.radius A A τ 0) w.2.1.2.1 X = 0
  · have hh' := (hu d hl hw (H:=0) (X:=X) (by rw [hev,norm_zero,mul_zero])).1
    obtain ⟨Y,hY,hy⟩ := active_magnitude d hi'' (lagged hj) h₁ hh'
    have hS : a'.S ≤ 1 := d.room.self_of_nhds.observation_time h₁ ht
    have hq' := release_supply (μ:=ν₀) a' hS (Move.changeResponse d X hi'' (lagged hj) l) p'
      ⟨Y,hY.limit (by decide : 16 ≤ 128),hy⟩
    refine (hq'.mono_measure Measure.restrict_le_self).mono ?_
    simp only [mul_zero]
    have := Alarm.Mass.pos t
    positivity
  have hk : (k : ℝ) ≤ A :=
    (Nat.cast_le.mpr (by omega : k ≤ Tangent.Radii.count A A τ)).trans (hlen d.fit)
  have he' := hE h₁ ht (ht'.2.trans (d.radius_upper hj))
  have hY := hport d.room.self_of_nhds h₁ ht (hstep F r₀) (d.narrow hn hj ht'.2)
  have hU (z : ℕ → Ω) : ‖d.room.self_of_nhds.jointRate (coord (F.grid.firstFace (-Critical.Budget.a*A)+1)) l z‖ ≤ Real.exp (L*A) := by
    refine ((d.room.self_of_nhds.jointRate_bound (coord (F.grid.firstFace (-Critical.Budget.a*A)+1)) h₁ z).trans (hcoord (r:=r₀) _ hl _ _ h₁)).trans ?_
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (by nlinarith only [q.beta,q.short,mul_le_mul_of_nonneg_left q.short q.beta.le])
  have hprev : ∀ a, i ≤ a → a < k → (shapeSensor d.room d.fit d.small (upperValue d)).rows.D a X ≤ A^(2*n*r+1)*H := by
    intro a ha' ha''
    exact current_lag d h hg hq x X hj.le (i:=a) (r:=2*n*r+1) (by omega) (by omega)
  exact active_entry_price d hs hc hP (hr d hl hw) h hj hi hi' h₁ ht ht' p'
    hφ hm hd (by linarith only [hn]) hM hk hA hγ.le hY hV hev hX hH hprev hU he' hK


end ShapeGauges
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solvePanelsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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
local notation "e" => torusOperatorMode 1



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
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

open Board
variable {k : ℕ}

variable {i l : ℕ} {D γ : ℝ}
open Even.Pieces Room
local notation "cost₀" => m.cost (Gauge.grid (stage)) (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solvePanelsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solvePanelsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {o n r : ℕ} {L : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
local notation "PT" => UnitTorus × UnitTorus
open Move
variable {t : ℝ}

theorem past_split (hi : i ≤ endIndex) (X : Bloc) (hj : j ≤ endIndex)
    (hl : l ≤ F.grid.k) {t : ℝ} (ht : t ∈ F.grid.arc l) (p : Ends)
    {z : ℕ → Ω} (hz : z ∈ (stageRoom).safe l) :
    let a := (stageRoom).contact hl ht
    kept board hj X hl ht p z = currentMark board hi X a p z -
      Shot.changeJet a (totalMotion board hi X (indices i)) (totalMotion board hj X l) p z := by
  intro a
  let b := board.site hi
  let v := forward (rad 0) w.2.1.2.1 X
  have he := Shot.restart a b z (a.principal.trans ((congrArg RealAxis.HeatSymbol.D
    (show a.a = b.a by unfold a b Board.site Room.contact; rfl)).trans b.principal.symm)) v.2.1
    (totalMotion board hj X l z) (totalMotion board hi X (indices i) z)
    (markedSource a p.1) (markedSource a p.2)
  rw [Shot.entry] at he
  rw [kept_eq,Set.indicator_of_mem hz]
  unfold shapeSlot
  exact he

def PastStrip (n r : ℕ) (X : Bloc) (hj : j+1 < endIndex) (H : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices (j+1)) (indices (j+2)), ∀ b, ∀ hx : b ∈ F.grid.arc l,
      b ∈ Set.Icc (rtime (j+1)) (rtime (j+2)) →
      let h₁ := hl.2.trans ((stage).scheduled board.fit board.small hj).bound
      let a := (stageRoom).contact h₁ hx
      ∀ p : Ends, ∀ i, ∀ hi : i ≤ j, j ≤ i+2*n*r →
        let hi' : i ≤ endIndex := hi.trans (by omega)
        let E := ((stageRoom).safe l \ board.outage n r) ∩ {z | board.absent hi' l b p z}
        Capped ((ν₀).restrict E) 16
          (Shot.changeJet a (totalMotion board hi' X (indices i)) (totalMotion board (lagged hj) X l) p)
          (Real.exp (A/4000)*H/(radiusTime b)^3)

theorem past_strip (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (n r : ℕ) (c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A τ M C : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape}
      (board : Board (F.pinned r₀) w N τ M), Regime C N τ →
      ∀ {H : ℝ} {X : Bloc} {j : ℕ} (hj : j+1 < Tangent.Radii.count N A τ),
      0 ≤ H → Move.Full board X 128 H c → ShapeGauges.PastView board n r X hj H →
      GateActive board n r X hj H → PastStrip board n r X hj H := by
  obtain ⟨γ,hγ,hy⟩ := Room.open_port q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((shape_switch_ready W φ ψ m B).and (hy.and (gate_costs m (4*(2*n*r+2)) hγ c)))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ)] with N hN hn
  intro A τ M C w F r₀ board hr H X j hj hh hs hv ha l hl t hx hu h₁ a p i hi h' hi' E
  have h₁' := hv l hl t hx hu p i hi h'
  have h₂ := ha l hl t hx hu p i hi h'
  obtain ⟨hw,hp,hk,hb⟩ := h₀' A (hN.trans board.fit.low)
  have hc := hp board.room.self_of_nhds h₁ hx (hw F r₀) (board.narrow hn hj hu.2)
  have hS : radiusTime t ≤ 1 := by
    have hu := board.room.self_of_nhds.observation_time h₁ hx
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  have hf := (GateRates.contracted (p:=p) h₁' hr hs (board.fit.positive.le.trans board.fit.low)
    h₁ hx ((board.level_le (show j+1 ≤ Tangent.Radii.count N A τ by omega) (by omega : i ≤ j+1) hr).trans hl.1)
    (board.fee_ratio hr hj hi h' hu).2 (by positivity)
    (fun z hz => hz.1.1) hc hk).mono (hb (Alarm.Mass.pos t) hS hh)
  have hY : E ⊆ board.room.self_of_nhds.safe l := fun _ hz => hz.1.1
  have hv := hf.sub (h₂.mono_measure (Measure.restrict_mono hY le_rfl)) (by decide)
  rw [add_halves] at hv
  refine hv.major (.of_forall fun z => ?_)
  dsimp only
  erw [active_read]

theorem past_panel (he : board.Sound n r) (ho : currentOldPrices board (C:=C) c (2*n*r))
    (h : Regime C N τ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2 * N ≤ 64)
    (x X : Bloc) (hj : j+1 < endIndex)
    (hwide : 2*n*r ≤ j)
    (hl : l ≤ (stage).grid.k) (hl' : indices (j+1) ≤ l)
    (ht : t ∈ (stage).grid.arc l) (hu : t ∈ Icc (rtime (j+1)) (rtime (j+2))) (p : Ends) :
    let z := h.geometry board.fit hg hq
    let P₀ := z.budget h.ready
    let H := rowNeed board P₀ z.size x X (j+1)
    Move.Full board X 128 H c → (∀ i, ∀ hi : i ≤ j, j ≤ i+2*n*r →
      let hi' : i ≤ endIndex := hi.trans (by omega)
      let E := ((stageRoom).safe l \ board.outage n r) ∩ {z | board.absent hi' l t p z}
      Capped ((ν₀).restrict E) 16 (Shot.changeJet ((stageRoom).contact hl ht)
        (totalMotion board hi' X (indices i)) (totalMotion board (lagged hj) X l) p)
        (Real.exp (A/4000)*H/(radiusTime t)^3)) →
    ∀ k : Fin (2*n*r+1), Capped ((ν₀).restrict (board.panelEvent hj n r l t p k)) 16
      (kept board (lagged hj) X hl ht p)
      (A^(oldPower (2*n*r))*H/(radiusTime t)^3 + Real.exp (A/4000)*H/(radiusTime t)^3) := by
  intro z P₀ H hs hf k
  let S := board.panelEvent hj n r l t p k
  let a := (stageRoom).contact hl ht
  have hS : MeasurableSet S := board.panel_meas hj he hl t p k
  have hY : S ⊆ (stageRoom).safe l := by
    unfold S panelEvent
    dsimp only
    split_ifs
    · exact Set.diff_subset
    · exact inter_subset_left.trans Set.diff_subset
  have hk : ¬ j < 2*n*r := not_lt.mpr hwide
  let i := j-k.val
  have hi : i ≤ j := Nat.sub_le _ _
  have hi' : j ≤ i+2*n*r := by unfold i;omega
  have hj' : i ≤ endIndex := hi.trans (by omega)
  have he' : S = ((stageRoom).safe l \ board.outage n r) ∩ {z | board.absent hj' l t p z} := by
    simp only [S,panelEvent,if_neg hk,i]
  have hw : ∀ᵐ z ∂((ν₀).restrict S), board.absent hj' l t p z := by
    filter_upwards [ae_restrict_mem hS] with w' hw
    rw [he'] at hw
    exact hw.2
  have hp := ho h hg hq x X hj hi hi' hs hl hl' ht hu p
    (Measure.restrict_mono hY le_rfl) hw
  refine priced_difference hS hp ?_ (fun _ hz => past_split board hj' X (lagged hj) hl ht p (hY hz))
  rw [he']
  exact hf i hi hi'

variable {board}
theorem ShapeScalable.current_cloud (h : ShapeScalable board X H (historyExponent m+52))
    (hi : i ≤ endIndex) (hl : l ≤ F.grid.k) (ht : t ∈ F.grid.arc l)
    (hr : ReadySwitch (stage)) (hβ : 1/β ≤ Real.exp A)
    (hf : (stageRoom).Port hl ht γ) (p : Ends) {E : Set (ℕ → Ω)}
    (he : MeasurableSet E) (hc : (ν₀).real E ≤ Real.exp (-(cloudRate m)*A)) (hh : 0 ≤ H) :
    Capped (ν₀) 16 (E.indicator (kept board hi X hl ht p)) H := by
  have hh' : Capped (ν₀) 128 (kept board hi X hl ht p)
      (24*Real.exp A^28*(3*Real.exp ((2*historyExponent m+60)*A)*H)) :=
    (h.slot_upper hi hl ht hr hβ hf p).mono (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith only [historyExponent_nonneg m])
          (stage).pos.le)) (by norm_num)) hh) (by positivity))
  exact (slot_exception he hh').mono
    (slot_rate (historyExponent_nonneg m) (board.fit.positive.le.trans board.fit.low)
      measureReal_nonneg hc hh)

variable (board)
def CurrentPrices (n r : ℕ) : Prop :=
  ∀ (h : Regime C N τ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2 * N ≤ 64),
    board.Sound n r → 2 ≤ τ*r →
    ∀ x X : Bloc, ∀ {j : ℕ} (hj : j+1 < endIndex), 2*n*r ≤ j →
    let z := h.geometry board.fit hg hq
    let P₀ := z.budget h.ready
    let H := rowNeed board P₀ z.size x X (j+1)
    0 ≤ H → Move.Full board X 128 H (historyExponent m+52) →
    ShapeScalable board X H (historyExponent m+52) →
    PastStrip board n r X hj H → RoughCurrent board X hj H

theorem current_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (n r : ℕ) :
    ∀ᶠ N in atTop, ∀ {A τ M C : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} (board : Board (F.pinned r₀) w N τ M),
      CurrentPrices board (C:=C) n r := by
  obtain ⟨γ,_,hy⟩ := Room.open_port q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((shape_switch_ready W φ ψ m B).and (hy.and ((paid_panels (2*n*r)).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),
    current_old_prices W φ ψ m B (historyExponent m+52)] with N hN hn ho
  intro A τ M C w F r₀ board h hg hq he hr x X j hj hv z P₀ H hh hs hsc hf l hl t hx hu h₁ p
  obtain ⟨hw,hp,hk,hβ⟩ := h₀' A (hN.trans board.fit.low)
  have hc := hp board.room.self_of_nhds h₁ hx (hw F r₀) (board.narrow hn hj hu.2)
  have hbad := hsc.current_cloud (lagged hj) h₁ hx (hw F r₀) hβ hc p he.1 he.2 hh
  have hprice := past_panel board he (ho (C:=C) board (2*n*r)) h hg hq x X hj hv
    h₁ hl.1 hx hu p hs (hf l hl t hx hu p)
  have hgood := covered_slots (E:=board.outage n r) (board.panelEvent hj n r l t p)
    (board.panel_meas hj he h₁ t p) hprice (by
      intro z hz hne
      refine board.panel_exists h hj (by linarith only [hn]) hr hl.2 hx hu p hz ?_
      by_contra hf'
      exact hne (by simp only [kept_eq,shapeSlot,Set.indicator_of_not_mem hf']))
  have h₂ : radiusTime t ≤ 1 := by
    have hu := board.room.self_of_nhds.observation_time h₁ hx
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  refine (hgood.split hbad (by decide) ?_).mono (hk hh (Alarm.Mass.pos t) h₂)
  filter_upwards with z
  by_cases hz : z ∈ board.outage n r
  · rw [Set.indicator_of_mem hz]
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [Set.indicator_of_mem (Set.mem_compl hz)]
  exact le_add_of_nonneg_right (norm_nonneg _)


end ShapeGauges
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveEighthLaterOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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
local notation "e" => torusOperatorMode 1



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
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

open Board
variable {k : ℕ}

variable {i l : ℕ} {D γ : ℝ}
open Even.Pieces Room
local notation "cost₀" => m.cost (Gauge.grid (stage)) (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solveEighthLaterSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveEighthLaterBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {o n r : ℕ} {L : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
local notation "PT" => UnitTorus × UnitTorus
open Move

theorem late_eighth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (hh : 103 < m.H) (n r : ℕ) (τ M : ℝ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {J C : ℝ} {w : Input}
    (board : Board (F.pinned r₀) w A τ M), τ ≤ 1/5000000000 → w ∈ Plate β J A →
    board.SafeCost → board.Certified → board.Pulses → board.Sound n r → 2 ≤ τ*r →
    board.ArcPrices (historyExponent m+52) →
    ∀ (h : Regime C A τ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2 * A ≤ 64)
      {a b : ℝ} {Y : MatrixData}, |a| ≤ A → |b| ≤ A → ‖Y‖ ≤ A →
      ∀ (x : Bloc) {j : ℕ} (hj : j+1 < Tangent.Radii.count A A τ),
      let z := h.geometry board.fit hg hq
      let p := z.budget h.ready
      let X := Match.ShapeSolve.test p a b Y x
      let H := rowNeed board p z.size x X (j+1)
      ‖forward (Tangent.Radii.radius A A τ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      ShapeGauges.PastView board n r X hj H → EighthTests board X hj H := by
  let c := historyExponent m+52
  filter_upwards [young_bound W φ ψ m hB hp (2*n*r) τ M,
    current_prices W φ ψ m B n r,activation W φ ψ m B hh n r τ M,
    past_strip W φ ψ m B n r c,current_living W φ ψ m B c,
    current_reserve W φ ψ m B,Move.full_moments W φ ψ m B hh,shape_scalable W φ ψ m B]
    with A hy hcost hact hstrip hlive hreserve hf hsc
  intro F r₀ J C w board he hP hsafe hcert hpulse hS hr hE h hg hq a b Y ha hb hY x j hj z p X H hX hv
  have hw : w.2.1.2.1 ≤ 1 :=
    (h.weak hg hq).trans (Real.rpow_le_one_of_one_le_of_nonpos h.ready.large (by norm_num))
  have hl : A/2 ≤ -w.1 := by linarith only [hP.1,(F.pinned r₀).pos]
  have hw' : board.room.self_of_nhds.data.g ≤ 1 :=
    (values board.room.self_of_nhds.pos w.2.1 board.room.self_of_nhds.inside).2.1.trans_le hw
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  have hfull := (hf board hl hw' hX).1
  have hr' : currentAllowance board X hj H := hreserve board he h hg hq x X hj
  refine hlive board he hpulse h hj X hH hfull hr' ?_
  rcases lt_or_ge j (2*n*r) with h₁|h₁
  · exact hy board hP hsafe hcert h hg hq ha hb hY x hj h₁ hH
  have ha' := hact board hcert hsafe hP hE h hg hq x X hj hH hX
  have ht := hstrip board h hj hH hfull hv ha'
  exact hcost board h hg hq hS hr x X hj h₁ hH hfull (hsc board hl hw' hX) ht

end ShapeGauges
end Critical.Shield.Method.Vary
end
