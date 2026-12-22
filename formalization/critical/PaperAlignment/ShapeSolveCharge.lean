import PaperAlignment.ShapeMovedQuiet
import PaperAlignment.ShapeMovedDepth
import Critical.TangentThermalJoint
import Critical.TangentThermalStamp
import Critical.TangentThermalPreseparate
import Critical.TangentThermalPreladder
import Critical.TangentThermalPreold
import Critical.TangentThermalPrecoarse
import Critical.TangentThermalReserve
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveChargeOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance solveChargeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveChargeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {o n r : ℕ} {L : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
local notation "PT" => UnitTorus × UnitTorus
open Move
def rowPrice (_hj : j ≤ endIndex) (X : Bloc) : ℝ := (d₀).rows.D j X

theorem rowPrice_nonnegative (hj : j ≤ endIndex) (X : Bloc) : 0 ≤ rowPrice board hj X :=
  ENNReal.toReal_nonneg

theorem current_charge (hj : j ≤ endIndex) (X : Bloc) (p : PT) :
    eLpNorm (fun z => Reading.report (board.site hj).positive (Move.current board hj hj X z) p) 128
      ((ν₀).restrict ((stageRoom).safe (indices j))) ≤ ENNReal.ofReal (rowPrice board hj X) := by
  have hh : eLpNorm ((d₀).sample j X p) 128 ((d₀).law j) ≤ ENNReal.ofReal (rowPrice board hj X) := by
    change _ ≤ ENNReal.ofReal ((d₀).depth j X).toReal
    rw [ENNReal.ofReal_toReal (old_depth board hj X)]
    exact le_iSup (fun u => eLpNorm ((d₀).sample j X u) 128 ((d₀).law j)) p
  let c₁ := shapeCell board.room board.fit board.small j
  change eLpNorm (fun z => Reading.report c₁.positive (physicalRow board (upperValue board) j X z) p)
    128 ((ν₀).restrict ((stageRoom).safe (indices (min j (endIndex))))) ≤ _ at hh
  simp only [c₁,shapeCell,physicalRow,min_eq_left hj,upperValue_eq board hj X] at hh
  exact hh

theorem current_version (hj : j ≤ endIndex) (X : Bloc) :
    ∃ V : (ℕ → Ω) → Op, StronglyMeasurable V ∧ V =ᵐ[((ν₀).restrict ((stageRoom).safe (indices j)))] Move.current board hj hj X ∧
      ∀ p : UnitTorus × UnitTorus,
      Bound ((ν₀).restrict ((stageRoom).safe (indices j))) 128 (fun z => (board.site hj).S^3 *
        ‖physicalHeatSmoothedKernel (Shot.warm_pos (board.site hj).positive) (V z) p‖)
          (rowPrice board hj X) := by
  let r := (stage).scheduled board.fit board.small hj
  let T := Move.current board hj hj X
  have hm : AEStronglyMeasurable T ((ν₀).restrict ((stageRoom).safe (indices j))) :=
    (Move.live_mem board hj hj X).1
  let V := hm.mk T
  have hv : V =ᵐ[((ν₀).restrict ((stageRoom).safe (indices j)))] T := hm.ae_eq_mk.symm
  refine ⟨V,hm.stronglyMeasurable_mk,hv,?_⟩
  intro p
  let ht := Shot.warm_pos (board.site hj).positive
  let f (z) := Reading.report (board.site hj).positive (T z) p
  have he : Continuous (fun U : Op => (board.site hj).S^3 * ‖physicalHeatSmoothedKernel ht U p‖) :=
    continuous_const.mul (continuous_const.inner (continuous_id.clm_apply continuous_const)).norm
  refine ⟨rowPrice_nonnegative board hj X,(he.comp_stronglyMeasurable hm.stronglyMeasurable_mk).aestronglyMeasurable,?_⟩
  have hf : (fun z => (board.site hj).S^3 * ‖physicalHeatSmoothedKernel ht (V z) p‖)
      =ᵐ[((ν₀).restrict ((stageRoom).safe (indices j)))] fun z => ‖f z‖ := by
    filter_upwards [hv] with z hz
    change _ = ‖(((board.site hj).S^3:ℝ):ℂ)*physicalHeatSmoothedKernel ht (T z) p‖
    rw [hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (board.site hj).positive.le _)]
  rw [eLpNorm_congr_ae hf,eLpNorm_norm]
  simpa only [Nat.cast_ofNat] using current_charge board hj X p

theorem current_pair (hj : j ≤ endIndex) (X : Bloc) {κ r D E : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
    (hμ : μ ≤ ((ν₀).restrict ((stageRoom).safe (indices j)))) (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hD : 0 ≤ D) (hE : 0 ≤ E)
    {F' G : (ℕ → Ω) → H₀} {x y : UnitTorus}
    (hF : ∀ᵐ z ∂μ, LocalLeg (Shot.warm_pos (board.site hj).positive) (F' z) x r κ D)
    (hG : ∀ᵐ z ∂μ, LocalLeg (Shot.warm_pos (board.site hj).positive) (G z) y r κ E) :
    Capped μ 128 (fun z => (((board.site hj).S^3:ℝ):ℂ)*⟪F' z,Move.current board hj hj X z (G z)⟫_ℂ)
      ((D*E)*(radialCost hκ * r^4*rowPrice board hj X)) := by
  obtain ⟨V,hV,hv,hb⟩ := current_version board hj X
  refine random_pair (Shot.warm_pos (board.site hj).positive) (by decide : (64:ℕ) ≠ 0) hV (pow_nonneg (board.site hj).positive.le 3)
    (rowPrice_nonnegative board hj X) (fun u => (hb u).mono_measure hμ) hκ hr hu x y hD hE ?_
  filter_upwards [hF,hG,ae_mono hμ hv] with z hf hg he
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hg
  refine ⟨f,g,hf,hg,?_⟩
  dsimp only
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (board.site hj).positive.le _),
    he,hf',hg']

theorem current_cross (hi : i ≤ endIndex) (X : Bloc) {κ D t : ℝ}
    (hμ : μ ≤ ((ν₀).restrict ((stageRoom).safe (indices i))))
    (hκ : 0 < κ) (hu : A^2*Real.exp t ≤ 1) (hD : 0 ≤ D)
    {F' G : (ℕ → Ω) → H₀} {x y : UnitTorus}
    (hF : ∀ᵐ z ∂μ, LocalLeg (Shot.warm_pos (board.site hi).positive) (F' z) x (A^2*Real.exp t)
      κ (D*A/(board.site hi).S^2))
    (hG : ∀ᵐ z ∂μ, LocalLeg (Shot.warm_pos (board.site hi).positive) (G z) y (A^2*Real.exp t)
      κ (D*A/(board.site hi).S^2)) :
    Capped μ 128 (Move.traceEntry board hi hi X F' G)
      ((D^2*radialCost hκ)*A^10*(radiusTime t/(board.site hi).S)^5*rowPrice board hi X/radiusTime t^3) := by
  let b := board.site hi
  have hv := b.positive
  have ha := (stage).pos
  have hr : 0 < A^2*Real.exp t := by positivity
  have he : 0 ≤ D*A/b.S^2 := by positivity
  have hz := current_pair board hi X hμ hκ hr hu he he hF hG
  have hb : b.base^2 ≤ b.S^2 := by
    apply pow_le_pow_left₀ b.base_pos.le
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  refine (hz.weighted (g := Move.traceEntry board hi hi X F' G) (inv_nonneg.mpr hv.le) ?_).mono ?_
  · filter_upwards with z
    unfold Move.traceEntry
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (pow_nonneg b.positive.le _),
        ← mul_assoc,show b.S⁻¹*b.S^3 = b.S^2 by field_simp; ring]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · change b.S⁻¹*(D*A/b.S^2*(D*A/b.S^2)*(radialCost hκ*(A^2*Real.exp t)^4*rowPrice board hi X)) ≤
      D^2*radialCost hκ*A^10*(radiusTime t/b.S)^5*rowPrice board hi X/radiusTime t^3
    unfold radiusTime
    exact le_of_eq (by field_simp; ring)


variable {board}
omit [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure μ] in
private theorem choose_column {R κ L ε s : ℝ} {hs : 0 < s} {x : UnitTorus}
    {F : (ℕ → Ω) → H₀} (hr : 0 < R) (hu : R ≤ 1) (hk : 0 < κ)
    (h : ∀ᵐ z ∂μ, ∃ f, LocalLeg hs f x R κ L ∧ ‖F z - f‖ ≤ L*ε) :
    ∃ G : (ℕ → Ω) → H₀, (∀ᵐ z ∂μ, LocalLeg hs (G z) x R κ L) ∧
      ∀ᵐ z ∂μ, ‖G z‖ ≤ L ∧ ‖F z - G z‖ ≤ L*ε := by
  classical
  let p := fun z f => LocalLeg hs f x R κ L ∧ ‖F z - f‖ ≤ L*ε
  let G := fun z => if h : ∃ f, p z f then h.choose else 0
  have hh : ∀ᵐ z ∂μ, p z (G z) := by
    filter_upwards [h] with z hz
    dsimp only [G];rw [dif_pos hz]
    exact hz.choose_spec
  exact ⟨G,hh.mono fun _ h => h.1,hh.mono fun _ h => ⟨h.1.bound hr hu hk.le,h.2⟩⟩

theorem Move.Full.transported (h : Move.Full board X 128 H c)
    (hi : i ≤ endIndex) (hr : ReadySwitch (stage)) (hβ : 1/β ≤ Real.exp A)
    {D κ γ t : ℝ} (hd : 0 < D) (hk : 0 < κ) (hg : 0 < γ)
    (hμ : μ ≤ ((ν₀).restrict ((stageRoom).safe (indices i))))
    (hu : A^2*Real.exp t ≤ 1)
    {F' G : (ℕ → Ω) → H₀} {x y : UnitTorus}
    (hF : ∀ᵐ z ∂μ, ∃ g, LocalLeg (Shot.warm_pos (board.site hi).positive) g x (A^2*Real.exp t)
      κ (D*A/(board.site hi).S^2) ∧ ‖F' z-g‖ ≤ D*A/(board.site hi).S^2*Real.exp (-(γ*A^2)))
    (hG : ∀ᵐ z ∂μ, ∃ g, LocalLeg (Shot.warm_pos (board.site hi).positive) g y (A^2*Real.exp t)
      κ (D*A/(board.site hi).S^2) ∧ ‖G z-g‖ ≤ D*A/(board.site hi).S^2*Real.exp (-(γ*A^2))) :
    Capped μ 128 (Move.traceEntry board hi hi X F' G)
      ((D^2*radialCost hk)*A^10*(radiusTime t/(board.site hi).S)^5*rowPrice board hi X/radiusTime t^3 +
        crossFee A c D γ (board.site hi).S*H) := by
  have ha := (stage).pos
  have he : 0 < A^2*Real.exp t := by positivity
  obtain ⟨F₁,hf,hh⟩ := choose_column he hu hk hF
  obtain ⟨G',hg',hh'⟩ := choose_column he hu hk hG
  have hb := current_cross board hi X hμ hk hu hd.le hf hg'
  have hc := h.live_dist hi hi hr hβ hg (hμ.trans Measure.restrict_le_self) hh hh'
  refine hb.split hc (by decide) ?_
  filter_upwards with z
  have hv := norm_add_le (Move.traceEntry board hi hi X F₁ G' z) (Move.traceEntry board hi hi X F' G z - Move.traceEntry board hi hi X F₁ G' z)
  rwa [add_sub_cancel] at hv


end ShapeGauges
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solvePricesOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance solvePricesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solvePricesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {o n r : ℕ} {L : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
local notation "PT" => UnitTorus × UnitTorus
open Move
def rowNeed (p : Tangent.Budget) (Z : ℝ) (x X : Bloc) (j : ℕ) :=
  p.W j*(Readings.size Z x + peak p ((d₀).rows.series X))

theorem rowNeed_nn (p : Tangent.Budget) {Z : ℝ} (hz : 0 ≤ Z) (x X : Bloc) {j : ℕ}
    (hj : j ≤ endIndex) (hj' : j ≤ p.J) : 0 ≤ rowNeed board p Z x X j :=
  (rowPrice_nonnegative board hj X).trans (old_price board hj X p x hz hj')

theorem current_lag (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : Bloc) (hj : j ≤ endIndex)
    {r : ℕ} (hi : i ≤ j) (hi' : j ≤ i+r) :
    let z := h.geometry board.fit hg hq
    let p := z.budget h.ready
    rowPrice board (hi.trans hj) X ≤ A^r * rowNeed board p z.size x X j := by
  intro z p
  have hn := board.fit.positive.le
  have ha := hn.trans board.fit.low
  have hh : ∀ a ≤ endIndex, ∀ b ≤ a, z.W b ≤ A^(a-b)*z.W a := by
    intro a ha'
    induction a with
    | zero =>
      intro b hb
      obtain rfl := Nat.eq_zero_of_le_zero hb
      simp
    | succ a ih =>
      intro b hb
      rcases eq_or_lt_of_le hb with rfl|hb'
      · simp
      have hw : z.step a ^ (1/4:ℝ) ≤ A := by
        refine (Real.rpow_le_self_of_one_le (z.step_large a ha') (by norm_num)).trans
          ((h.bounds board.fit ha').2.2.trans ?_)
        rw [←Real.rpow_mul_natCast (zero_le_one.trans hn)]
        exact (Real.rpow_le_self_of_one_le hn (by push_cast;linarith only [h.short])).trans board.fit.low
      refine (ih (Nat.le_of_succ_le ha') b (Nat.le_of_lt_succ hb')).trans ?_
      rw [show a+1-b=a-b+1 by omega,pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((z.step_pow a ha').symm.le.trans
        (mul_le_mul_of_nonneg_right hw (z.positive _ ha').le)) (pow_nonneg (stage).pos.le _)
  have he := Blocks.le_peak (p := p) (s := (d₀).rows.series X) i (hi.trans hj)
  change (d₀).rows.D i X ≤ _ at he
  have hz : 0 ≤ z.size := by
    change 0 ≤ w.2.1.2.1 * N^(-1/50:ℝ)
    have h₀' := zero_lt_one.trans_le h.ready.large
    positivity
  have hm : 0 ≤ Readings.size z.size x :=
    add_nonneg (mul_nonneg (abs_nonneg _) hz) (expense_nonneg _ _ _)
  have hu : p.W i ≤ A^r * p.W j := (hh j hj i hi).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by omega)) (z.positive j hj).le)
  refine he.trans ?_
  unfold rowNeed
  rw [←mul_assoc,mul_comm (A^r*p.W j)]
  have he' := Blocks.le_peak (p := p) (s := (d₀).rows.series X) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at he'
  have hp := (rowPrice_nonnegative board (j:=0) (Nat.zero_le _) X).trans he'
  exact mul_le_mul (le_add_of_nonneg_left hm) hu (p.weight _ (hi.trans hj)).le (add_nonneg hm hp)

theorem current_step (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : Bloc) (hj : j < endIndex) :
    let z := h.geometry board.fit hg hq
    let p := z.budget h.ready
    rowPrice board hj.le X ≤ (N^τ)^2 * rowNeed board p z.size x X (j+1) := by
  intro z p
  have he := Blocks.le_peak (p := p) (s := (d₀).rows.series X) j hj.le
  change (d₀).rows.D j X ≤ _ at he
  have hz : 0 ≤ z.size := by
    change 0 ≤ w.2.1.2.1 * N^(-1/50:ℝ)
    have hn := zero_lt_one.trans_le h.ready.large
    positivity
  have hm : 0 ≤ Readings.size z.size x :=
    add_nonneg (mul_nonneg (abs_nonneg _) hz) (expense_nonneg _ _ _)
  have hp := rowNeed_nn board p hz x X hj hj
  have hs : z.step j ^ (1/4:ℝ) ≤ (N^τ)^2 :=
    (Real.rpow_le_self_of_one_le (z.step_large j hj) (by norm_num)).trans (h.bounds board.fit hj).2.2
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hs hp))
  unfold rowNeed
  rw [←mul_assoc]
  change peak p _ * z.W j ≤ z.step j ^ (1/4:ℝ) * z.W (j+1) * _
  rw [z.step_pow j hj,mul_comm (peak p _)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm) (z.positive j hj.le).le

def current_stamp (hi : j ≤ endIndex) (X : Bloc) (a : Contact (ℕ → Ω) β)
    (p : PT) (z : ℕ → Ω) : ℂ :=
  let b := board.site hi
  ((b.base^2:ℝ):ℂ)*⟪Shot.cooled a b p.1 z,Move.current board hi hi X z (Shot.cooled a b p.2 z)⟫_ℂ

theorem current_stamp_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hd : 0 < β) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {A N τ M : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape}
      (board : Board (F.pinned r₀) w N τ M) {i l : ℕ} (hi : i ≤ Tangent.Radii.count N A τ) (X : Bloc)
      (hl : l ≤ (F.pinned r₀).grid.k) {t : ℝ} (ht : t ∈ (F.pinned r₀).grid.arc l),
      Alarm.Thermal.Slender t → 4*(board.site hi).S ≤ radiusTime t →
      ∀ p : PT,
        let a := board.room.self_of_nhds.contact hl ht
        Capped ((Seed.product P : Measure (ℕ → Ω)).restrict
          (board.room.self_of_nhds.safe (level (F.pinned r₀) N τ i))) 128 (current_stamp board hi X a p)
          (B₀*(radiusTime t/(board.site hi).S)^5*rowPrice board hi X/(radiusTime t)^3) := by
  obtain ⟨C,κ,hC,hκ,hf⟩ := Shot.cooled_price hd
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨C^2*radialCost hκ,mul_nonneg (sq_nonneg _) (radialCost_nn hκ),?_⟩
  intro A N τ M w F r₀ board i l hi X hl t ht hs he p a
  let b := board.site hi
  have ha : Alarm.Thermal.Slender (-a.s) := by
    change Alarm.Thermal.Slender (-(-t))
    rwa [neg_neg]
  have hw : Real.exp (-a.s) = Real.exp t := by
    change Real.exp (-(-t)) = _
    rw [neg_neg]
  have hy : a.S = radiusTime t := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hv := b.positive
  have hh (x : UnitTorus) (z : ℕ → Ω) :
      LocalLeg (Shot.warm_pos b.positive) (Shot.cooled a b x z) x (Real.exp t) κ (C/b.S^2) := by
    rw [← hw]
    exact hf a b board.room.self_of_nhds.cube rfl rfl ha (he.trans_eq hy.symm) z
      (board.room.self_of_nhds.prior_prepared hl ht (Real.exp_pos _) rfl z) x
  have hD : 0 ≤ C/b.S^2 := by positivity
  have hz := current_pair board hi X (F' := Shot.cooled a b p.1) (G := Shot.cooled a b p.2)
    le_rfl hκ (Real.exp_pos t) hs.1 hD hD (.of_forall (hh p.1)) (.of_forall (hh p.2))
  have hb : b.base^2 ≤ b.S^2 := by
    apply pow_le_pow_left₀ b.base_pos.le
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  refine (hz.weighted (g := current_stamp board hi X a p) (inv_nonneg.mpr hv.le) ?_).mono ?_
  · filter_upwards with z
    unfold current_stamp
    dsimp only
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (pow_nonneg b.positive.le _),
        ← mul_assoc,show b.S⁻¹*b.S^3 = b.S^2 by field_simp; ring]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · change b.S⁻¹*(C/b.S^2*(C/b.S^2)*(radialCost hκ*Real.exp t^4*rowPrice board hi X)) ≤
      C^2*radialCost hκ*(radiusTime t/b.S)^5*rowPrice board hi X/radiusTime t^3
    unfold radiusTime
    exact le_of_eq (by field_simp; ring)


end ShapeGauges
end Critical.Shield.Method.Vary
end
