import PaperAlignment.ShapeSolveLedgerDual
import Critical.AnnulusFreeGradientTwinDone
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance movedPrices_annFreeGradReserveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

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
variable {z z' : ℕ → Ω}
set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Spatial.Fourth Tangent.FreeSum
variable {κ r a : ℝ} {i : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₁" => Real.sqrt (τ)

open Shot

theorem shape_link_reserve (m : Method q.setup) (hk : 0 < κ) (C : ℝ)
    {δ γ : ℝ} (hd : 0 < δ) (hg : δ ≤ γ) (hl : 4*δ ≤ κ*m.C) :
    ∀ᶠ A in atTop, ∀ {φ : UnitTorusMollifier} {s : Gauge W φ m B A} {k J : ℕ}, k ≤ s.grid.k →
      ∀ {Z : ℝ}, 1 ≤ Z → Z ≤ A → entryCharge m hk C Z J ≤ A →
      LinkBudget s k J hk (Real.exp (2*γ*A)^2) (Real.exp (-δ*A)) (gatePrice m hk C Z) := by
  let c := linkGain hk (gatePrice m hk C 1)
  have hc : 0 ≤ c := linkGain_nn hk (gatePrice_nonneg m hk C zero_le_one)
  filter_upwards [cube_allowance hd (q.setup.loss.K*c),eventually_ge_atTop (2:ℝ)]
    with A ha hA φ s k J hK Z hz hu he
  let H := linkGain hk (gatePrice m hk C Z)
  have hZ := gatePrice_nonneg m hk C (zero_le_one.trans hz)
  have hH : 0 ≤ H := linkGain_nn hk hZ
  have ht := s.pos
  have hg' := hd.trans_le hg
  refine ⟨one_le_pow₀ (Real.one_le_exp_iff.mpr (by positivity)),hZ,
    (Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hd]) ht.le),?_,?_,?_⟩
  · rw [←mul_pow,←Real.exp_add]
    apply one_le_pow₀
    rw [Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_right hg ht.le,mul_pos hd ht]
  · rw [sq,←Real.exp_add,Real.exp_le_exp]
    have hn : A ≤ 2*(⌊A⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one A,hA]
    unfold rangeFactor
    linarith only [hk,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg ⌊A⌋₊),
      mul_le_mul_of_nonneg_left hn hd.le]
  have hk' : (k:ℝ) ≤ q.setup.loss.K*A := (Nat.cast_le.mpr hK).trans s.grid.count
  have hH' : H ≤ c*A := (charge_factor m hk C hz).trans (mul_le_mul_of_nonneg_left hu hc)
  have hn : 0 ≤ q.setup.loss.K*A := (Nat.cast_nonneg _).trans hk'
  have he' : scaleGain q H J ≤ A/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
    exact he
  refine (mul_le_mul
    (mul_le_mul he' hk' (Nat.cast_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_right hH' (Real.exp_pos _).le)
    (mul_nonneg hH (Real.exp_pos _).le) (by positivity)).trans ?_
  rw [neg_mul,Real.exp_neg]
  calc
    _ = (q.setup.loss.K*c*A^3 / Real.exp (δ*A))/2 := by rw [div_eq_mul_inv _ (Real.exp _)]; ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_one (Real.exp_pos _)).mpr ha) (by norm_num)


open Shot Screen.CutHeat Tangent.Cylindrical.Channel
variable {γ c δ θ ξ : ℝ} {n : ℕ} {h}

private theorem moved_twin_count {γ : ℝ} (hγ : 0 < γ) (L : ℝ) :
    ∀ᶠ A : ℝ in atTop, 1 ≤ Real.exp (γ*A) ∧ L*A ≤ Real.exp (γ*A) := by
  filter_upwards [eventually_ge_atTop (4*L/γ^2),eventually_ge_atTop (0:ℝ)] with A ha hA
  have he := (div_le_iff₀ (by positivity : 0 < γ^2)).mp ha
  have hh : γ*A/2 ≤ Real.exp (γ*A/2) := by linarith only [Real.add_one_le_exp (γ*A/2)]
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at hs
  exact ⟨Real.one_le_exp_iff.mpr (by positivity),le_trans
    (by nlinarith only [mul_le_mul_of_nonneg_right he hA]) hs⟩


theorem shape_ready_pair (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hd : 0 < δ) :
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1) {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A}, ReadyPair s δ := by
  filter_upwards [eventually_ge_atTop (64:ℝ),
    eventually_ge_atTop (2*periodHeat4Real_uniform.choose),
    eventually_ge_atTop (sizeRate (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) + sizeRate m.d.φ),
    moved_twin_count (by positivity : 0 < δ/2) q.setup.loss.K,
    moved_twin_count (by norm_num : (0:ℝ) < 1) q.setup.loss.K] with A ha hb hc hu hv tₛ htₛ s
  refine ⟨ha,hb,hc,?_,?_⟩
  · intro l hl
    have hh := (Nat.cast_le.mpr hl.le).trans (s.grid.count.trans hu.2)
    have he : Real.sqrt (1/Real.exp (δ*A)) = (Real.exp (δ/2*A))⁻¹ := by
      rw [one_div,Real.sqrt_inv,show δ*A = δ/2*A+δ/2*A by ring,Real.exp_add,
        ← sq,Real.sqrt_sq (Real.exp_pos _).le]
    rw [he,← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr hh
  · intro l hl
    have hh := (Nat.cast_le.mpr hl.le).trans (s.grid.count.trans hv.2)
    rw [one_mul] at hh
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr hh


end Room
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

open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance movedPrices_annularGradientControlSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedPrices_annularGradientControlBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum

open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))

local notation "π₀" => coord (endLevel+1)
local notation "t₀" => 1/(ord:ℝ)
local notation "i₀" => level s N θ j

variable {κ Y : ℝ}

open Room (HeatedColumn column)

local notation "D₂" => Real.exp (-256*((historyExponent m+63)*A))

local notation "ε₀" => 1/N^12

open Room (ScaledEighth)


open Shot.Backheat Room
local notation "D₃" => Real.exp (-256*((historyExponent m+64)*A))


variable {γ c δ ξ : ℝ}


theorem shape_sensor_charges (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (K : ℝ)
    (n : ℕ) (hγ : 0 < γ) (hc : 0 < c) (hC : 0 ≤ C) (hξ : 22 ≤ ξ)
    (hk : 0 < κ) (hκ : 2*κ*m.C ≤ 1) (hm : 0 < m.C)
    (ht : 0 < θ) (hu : θ ≤ 1) :
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1) {A M J : ℝ} {w : Input} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A}
      (d : Board s w N θ M), 1 ≤ w.2.1.2.1 * A → w ∈ Plate β J A →
      ∀ {j}, j ≤ Tangent.Radii.count N A θ →
        d.TamePrefix j n K γ c C ξ → d.SensorPrices j n κ := by
  let δ := min (min 1 (κ*m.C/4)) (min γ c)
  have hd : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) (lt_min hγ hc)
  have h₁ : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : 4*δ ≤ κ*m.C := by
    have hh : δ ≤ κ*m.C/4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hh]
  have h₃ : δ ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : δ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((shape_plane_universal (W:=W) (B:=B) φ ψ m).and
      (shape_link_reserve (W:=W) (B:=B) m hk C hd h₃ h₂))
  filter_upwards [charge_power m hk C n ht hu (κ/8),gradient_budget q.setup (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) hk ht C 0,
    eventually_ge_atTop A₀,eventually_ge_atTop (2*periodHeat4Real_uniform.choose),
    eventually_ge_atTop (sizeRate (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) + sizeRate m.d.φ),eventually_ge_atTop (responseGain m),
    eventually_ge_atTop (8*κ)] with N hp hn hn' hA hL hR hA' tₛ htₛ A M J w s d hga hP j hj hpre
  obtain ⟨hZ,hz,he,hpb⟩ := hp
  obtain ⟨hs,E,hE,hμ,hz'⟩ := hpre
  obtain ⟨hh,hr,hε,hi⟩ := d.exposure_radius hP hj hn.1 hn.2.2.1
  obtain ⟨hc₁,hc₂⟩ := h₀' A (hn'.trans d.fit.low)
  have hb := hc₂ (s:=s) (J:=n) hs hZ (hz.trans d.fit.low) (he.trans d.fit.low)
  refine ⟨E,hE,hμ,?_⟩
  filter_upwards [d.room.self_of_nhds.resolved_safe (s.grid.firstFace (-Critical.Budget.a*A)+1) hs] with z hres
  intro hv hs' hmol
  have hp := hz' z hv
  have hcost := hc₁ (r:=⟨tₛ,htₛ⟩) d.room.self_of_nhds hP.1 (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _) K hp.1
  have hlast (L : ℝ) := hp.rates hga hcost hC hξ (hA.trans d.fit.low)
    (hL.trans d.fit.low) (hR.trans d.fit.low) hk hκ (hA'.trans d.fit.low) h₄ h₁ d.fit.low
    hZ hpb hb (hr.trans hh) (d.fit.pos hj) (hr.trans (by linarith only [d.fit.pos hj]))
    hε hi (hres hs') hmol L
  exact ⟨(hlast 0).1,fun L => (hlast L).2⟩

theorem shape_sensor_pairs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (K : ℝ)
    (n : ℕ) (hγ : 0 < γ) (hc : 0 < c) (hC : 0 ≤ C) (hξ : 22 ≤ ξ)
    (hk : 0 < κ) (hκ : 2*κ*m.C ≤ 1) (hm : 0 < m.C)
    (ht : 0 < θ) (hu : θ ≤ 1) :
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1) {A M J : ℝ} {w : Input} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A}
      (d : Board s w N θ M), 0 ≤ w.2.1.2.1 → w ∈ Plate β J A →
      ∀ {j}, j ≤ Tangent.Radii.count N A θ →
        d.TamePrefix j n K γ c C ξ → d.PairPrices j n κ := by
  let δ := min (min 1 (κ*m.C/4)) (min γ c)
  have hd : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) (lt_min hγ hc)
  have h₁ : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : 4*δ ≤ κ*m.C := by
    have hh : δ ≤ κ*m.C/4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hh]
  have h₃ : δ ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : δ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((shape_plane_universal (W:=W) (B:=B) φ ψ m).and
      (shape_link_reserve (W:=W) (B:=B) m hk C hd h₃ h₂))
  filter_upwards [charge_power m hk C n ht hu (κ/8),gradient_budget q.setup (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) hk ht C 0,
    eventually_ge_atTop A₀,eventually_ge_atTop (2*periodHeat4Real_uniform.choose),
    eventually_ge_atTop (8*κ)] with N hp hn hn' hA hA' tₛ htₛ A M J w s d hga hP j hj hpre
  obtain ⟨hZ,hz,he,_⟩ := hp
  obtain ⟨hs,E,hE,hμ,hz'⟩ := hpre
  obtain ⟨hh,hr,_⟩ := d.exposure_radius hP hj hn.1 hn.2.2.1
  obtain ⟨hc₁,hc₂⟩ := h₀' A (hn'.trans d.fit.low)
  have hb := hc₂ (s:=s) (J:=n) hs hZ (hz.trans d.fit.low) (he.trans d.fit.low)
  refine ⟨E,hE,hμ,?_⟩
  intro z hv z' hv' hres hres' hmol a x R hL hprice
  have hp := hz' z hv
  have hcost := hc₁ (r:=⟨tₛ,htₛ⟩) d.room.self_of_nhds hP.1 (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _) K hp.1
  exact hp.moved (hz' z' hv') hcost hC hξ (hA.trans d.fit.low)
    hk hκ (hA'.trans d.fit.low) hd.le h₄ h₁ hZ hb (hr.trans hh)
    hmol hres hres' (d.fit.pos hj) (hr.trans (by linarith only [d.fit.pos hj]))
    ((by norm_num : (1:ℝ) ≤ 100).trans hn.1) hga ht he hL hprice

theorem shape_sensor_cross (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (K : ℝ)
    (n : ℕ) (hγ : 0 < γ) (hc : 0 < c) (hC : 0 ≤ C) (hξ : 22 ≤ ξ)
    (hk : 0 < κ) (hκ : 2*κ*m.C ≤ 1) (hm : 0 < m.C)
    (ht : 0 < θ) (hu : θ ≤ 1) :
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1) {A M J : ℝ} {w : Input} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A}
      (d : Board s w N θ M), 0 ≤ w.2.1.2.1 → w ∈ Plate β J A →
      ∀ {j}, j ≤ Tangent.Radii.count N A θ →
        d.TamePrefix j n K γ c C ξ → d.CrossPrices j n κ := by
  let δ := min (min 1 (κ*m.C/4)) (min γ c)
  have hd : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) (lt_min hγ hc)
  have h₁ : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : 4*δ ≤ κ*m.C := by
    have hh : δ ≤ κ*m.C/4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hh]
  have h₃ : δ ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : δ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((shape_plane_universal (W:=W) (B:=B) φ ψ m).and
      (shape_link_reserve (W:=W) (B:=B) m hk C hd h₃ h₂))
  filter_upwards [charge_power m hk C n ht hu (κ/8),gradient_budget q.setup (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) hk ht C 0,
    eventually_ge_atTop A₀,eventually_ge_atTop (2*periodHeat4Real_uniform.choose),
    eventually_ge_atTop (8*κ)] with N hp hn hn' hA hA' tₛ htₛ A M J w s d hga hP j hj hpre
  obtain ⟨hZ,hz,he,_⟩ := hp
  obtain ⟨hs,E,hE,hμ,hz'⟩ := hpre
  obtain ⟨hh,hr,_⟩ := d.exposure_radius hP hj hn.1 hn.2.2.1
  obtain ⟨hc₁,hc₂⟩ := h₀' A (hn'.trans d.fit.low)
  have hb := hc₂ (s:=s) (J:=n) hs hZ (hz.trans d.fit.low) (he.trans d.fit.low)
  refine ⟨E,hE,hμ,?_⟩
  intro z hv z' hv' hres hres' hmol hb₁ hb₂ a x R hR hL hprice
  have hp := hz' z hv
  have hcost := hc₁ (r:=⟨tₛ,htₛ⟩) d.room.self_of_nhds hP.1 (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _) K hp.1
  have hw := hp.linked (hz' z' hv') hcost hC hξ (hA.trans d.fit.low)
    hk hκ (hA'.trans d.fit.low) hd.le h₄ h₁ hZ (hr.trans hh) hmol
  have hn₂ : 2 ≤ N := (by norm_num : (2:ℝ) ≤ 100).trans hn.1
  have hD : gradientSize N θ ≤ N := by
    unfold gradientSize localCap
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hn₂] : (1:ℝ) ≤ N)
      (by linarith only [hu] : θ/8/512 ≤ 1)).trans_eq (Real.rpow_one N)
  have hD' : 0 ≤ gradientSize N θ := by
    have := d.fit.positive
    unfold gradientSize localCap
    positivity
  exact hb.local_moved hs hp.2.1.active.1 hres hres' hw hga (mul_nonneg hga hD')
    (mul_le_mul_of_nonneg_left hD hga) hb₁ hb₂ hn₂ he (d.fit.pos hj) hR hL hprice

theorem shape_twin_rule (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (K γ : ℝ) (n : ℕ) (hδ : 0 < δ) (hC : 0 ≤ C) (hξ : 22 ≤ ξ)
    (hH : 0 ≤ H) (hk : 0 < κ) (ht : 0 < θ) (hu : θ ≤ 1) :
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1) {A M J : ℝ} {w : Input} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A}
      (d : Board s w N θ M), 1 ≤ w.2.1.2.1*A → w ∈ Plate β J A →
      ∀ {j}, j ≤ Tangent.Radii.count N A θ → d.TwinRule j n K H γ δ C ξ κ := by
  obtain ⟨G,hG⟩ := pair_differential ψ_smooth 2
  obtain ⟨L,hL⟩ := family.probe_differential (K^2/(10*q.setup.δ))
  have hk' : 0 < 2*κ := by positivity
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((shape_plane_universal (W:=W) (B:=B) φ ψ m).and (shape_ready_pair (W:=W) (B:=B) φ ψ m hδ))
  filter_upwards [twin_prices q hk' C H (zero_le_one.trans hG.positive) hL.nonneg n ht hu,
    gradient_budget q.setup (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) hk ht C 0,eventually_ge_atTop A₀] with
    N hp hn hn' tₛ htₛ A M J w s d hga hP j hj
  obtain ⟨hh,hr,_⟩ := d.exposure_radius hP hj hn.1 hn.2.2.1
  obtain ⟨hc₁,hc₂⟩ := h₀' A (hn'.trans d.fit.low)
  have hN : 1 ≤ N := by linarith only [hn.1]
  have hD : gradientSize N θ ≤ N := by
    unfold gradientSize localCap
    exact (Real.rpow_le_rpow_of_exponent_le hN
      (by linarith only [hu] : θ/8/512 ≤ 1)).trans_eq (Real.rpow_one N)
  have ha := nonneg_of_mul_nonneg_left (zero_le_one.trans hga) s.pos
  unfold TwinRule
  dsimp only
  intro hs z z' p p' hz hz' hm hm' h₁ h₂ hE x R hb hl hc hclose D
  have hcost := hc₁ (r:=⟨tₛ,htₛ⟩) d.room.self_of_nhds hP.1
    (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _) K p.1
  exact p.local_change p' (hc₂ htₛ) hga hcost hC hξ hδ hG hL hH hk'
    (zero_le_one.trans hp.1) (zero_le_one.trans hN) hp.2 (hr.trans hh)
    hz hz' hm hm' h₁ h₂ hE (mul_le_mul_of_nonneg_left hD ha) hb hl hc rfl hclose D

end Board
end Gauge
end Critical.Shield.Method.Vary
end