import PaperAlignment.ShapeMovedRotation
import PaperAlignment.ShapeMovedFringe
import PaperAlignment.ShapeMovedSubtract

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedTravelOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedTravelSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedTravelBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))
open Room Outer Outer.Start
private theorem fields_meas {α Z E : Type} [MeasurableSpace α] [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n l : ℕ} [NeZero n]
    (hm : 4*l ≤ n) (dcoef : ℝ)
    (Y V : α → FreeSum.Cell n → Z → ℝ)
    (h : α → FreeSum.Cell n → E) (P : α → FreeSum.Cell n → Z → E)
    (hY : ∀ i, Measurable (fun q : α × Z => Y q.1 i q.2))
    (hV : ∀ i, Measurable (fun q : α × Z => V q.1 i q.2))
    (hh : ∀ i, StronglyMeasurable (fun q : α × Z => h q.1 i))
    (hP : ∀ i, StronglyMeasurable (fun q : α × Z => P q.1 i q.2)) :
    StronglyMeasurable (fun q : α × Z => whirl hm (Y q.1) (V q.1) (h q.1) (P q.1) dcoef q.2) := by
  unfold whirl
  apply StronglyMeasurable.const_smul
  refine Finset.stronglyMeasurable_sum _ fun i _ => ?_
  refine Finset.stronglyMeasurable_sum _ fun k _ => ?_
  apply StronglyMeasurable.const_smul
  exact ((hV k).stronglyMeasurable.smul (hP i)).sub ((hY i).stronglyMeasurable.smul (hh k))

theorem twist_meas (hj : j < endIndex) (X : Bloc) :
    StronglyMeasurable (fun z : UnitTorus × (ℕ → Ω) => Move.twist board hj X z.2 z.1) := by
  let S := (board.pairs (k:=j+1) hj).stencil (endLevel)
  let Y := (shapeMotion board (k:=j+1) hj X).measures.realize W S
  letI := board.slice_pos hj
  exact fields_meas (board.slice_order hj) (board.rowDen hj) (Move.rowValue board hj X) (board.rowNoise hj)
    (board.rowBasis hj) (Move.rowGradient board hj X)
    (fun i => Y.tested (board.rowTag hj i))
    (fun i => scalarSample_measurable W (S.measured (board.rowTag hj i)))
    (fun i => (S.measured (board.rowTag hj i)).comp_measurable measurable_fst)
    (fun i => Y.moved (board.rowTag hj i))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem move_integrals {X E : Type} [MeasurableSpace X] {μ : Measure (X × X)}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E]
    (x : UnitTorus) (J : E ≃ₗᵢ[ℝ] E)
    (T : X → UnitTorus → E) (h : StronglyMeasurable (fun z : UnitTorus × X => T z.2 z.1))
    (ht : ∀ t, ∀ᵐ z ∂μ, J (T z.1 t) = T z.2 (t+x)) :
    ∀ᵐ z ∂μ, J (∫ t, T z.1 t) = ∫ t, T z.2 t := by
  letI : MeasurableSpace E := borel _
  letI : BorelSpace E := ⟨rfl⟩
  have ha : Measurable (fun a : UnitTorus × (X × X) => J (T a.2.1 a.1)) :=
    J.continuous.measurable.comp
      (h.measurable.comp (measurable_fst.prodMk measurable_snd.fst))
  have hb : Measurable (fun a : UnitTorus × (X × X) => T a.2.2 (a.1+x)) :=
    h.measurable.comp
      ((measurable_fst.add_const x).prodMk measurable_snd.snd)
  have he : ∀ᵐ z ∂μ, ∀ᵐ t ∂(volume : Measure UnitTorus), J (T z.1 t) = T z.2 (t+x) :=
    (Measure.ae_ae_comm (p:=fun t (z : X × X) => J (T z.1 t) = T z.2 (t+x))
      (measurableSet_eq_fun ha hb)).mp (.of_forall fun t => ht t)
  filter_upwards [he] with z hz
  calc
    _ = ∫ t, J (T z.1 t) := (J.toLinearIsometry.integral_comp_comm _).symm
    _ = ∫ t, T z.2 (t+x) := integral_congr_ae hz
    _ = _ := integral_add_right_eq_self (T z.2) x

theorem shift_average (hm : MovingProbes m) (hc : (stageRoom).FrozenMatch)
    (hs : board.ShiftClosed π) {hj : j < endIndex} (h : Travels board π hj.le X) :
    ∀ᵐ z ∂π.law, shiftBundle (endLevel+1) x (∫ t, Move.twist board hj X z.1 t) =
       ∫ t, Move.twist board hj X z.2 t := by
  letI : IsProbabilityMeasure π.law := π.probability
  exact move_integrals x (shiftBundle (endLevel+1) x)
    (Move.twist board hj X) (twist_meas board hj X) (h.shift_twist (hj:=hj) hm hc hs)

theorem travels (hm : MovingProbes m) (hc : (stageRoom).FrozenMatch) (hs : board.ShiftClosed π)
    (hj : j ≤ endIndex) (X : Bloc) : Travels board π hj X := by
  induction j with
  | zero =>
    have hn (z : ℕ → Ω) : (shapeMotion board (Nat.zero_le (endIndex)) X).perturb.average volume z = 0 := by
      unfold Tangent.Motion.average
      have hh : (fun t => (shapeMotion board (Nat.zero_le (endIndex)) X).perturb.raw t z) =
          fun _ => 0 := by
        funext t
        exact board.motion_first X t z
      rw [hh,integral_zero]
    exact .of_forall fun z => by rw [hn,hn,map_zero]
  | succ j ih =>
    have hp := ih (Nat.le_of_succ_le hj)
    have hw := Move.whirl_average board hj X
    filter_upwards [hp,shift_average board π hm hc hs (hj:=hj) hp,
      π.left.quasiMeasurePreserving.ae hw,π.right.quasiMeasurePreserving.ae hw] with z hz ht h₁ h₂
    rw [← h₁,← h₂,map_sub,hz] at ht
    exact sub_left_inj.mp ht


theorem projected_mem (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁) :
    Integrable (fun z => (-normalization A (rₓ) w.2.1.2.1 X) • Move.rowGradient board hj X t i z) (ν₀) := by
  let c := Shot.factor A (rₓ) w.2.1.2.1 X
  have hc : 0 < c := Shot.factor_pos A (rₓ) w.2.1.2.1 X
  let b := motionRows board X (j+1) j
  have he : Even.Bound ν₀ 128 (b.read (tile t i)) (Real.exp (10*A)*c/c) := by
    rw [mul_div_cancel_right₀ _ hc.ne']
    have hv : Measurable (b.read (tile t i)) :=
      b.measured.comp (measurable_const.prodMk measurable_id)
    refine ⟨(Real.exp_pos _).le,hv.aestronglyMeasurable,?_⟩
    refine (eLpNorm_mono (g:=fun _ => Real.exp (10*A)) ?_).trans ?_
    · intro z
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact b.bound _ _
    rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
    simp [Real.enorm_eq_ofReal_abs]
  have hb := Move.row_primitive board hj X t i (Move.row_extreme board hj X t i (π:=Real.exp (10*A)*c) he)
  have hy : MemLp (fun z => ‖(-normalization A (rₓ) w.2.1.2.1 X) • Move.rowGradient board hj X t i z‖) 128 (ν₀) :=
    ⟨hb.meas.aestronglyMeasurable,hb.bound.trans_lt ENNReal.ofReal_lt_top⟩
  exact (integrable_norm_iff ((Move.primitive_strong board hj X t i).const_smul (-normalization A (rₓ) w.2.1.2.1 X)).aestronglyMeasurable).mp
    (hy.integrable (by norm_num))


private theorem marginals {f g : (ℕ → Ω) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ᵐ z ∂π.law, f z.1 = g z.2) : (ν₀).map g = (ν₀).map f := by
  calc
    _ = π.law.map (g ∘ Prod.snd) := by rw [← Measure.map_map hg π.right.measurable,π.right.map_eq]
    _ = π.law.map (f ∘ Prod.fst) := Measure.map_congr (he.mono fun _ hz => hz.symm)
    _ = _ := by rw [← Measure.map_map hf π.left.measurable,π.left.map_eq]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem moved_tiles {n : ℕ} [NeZero n] (t : UnitTorus) (i k : FreeSum.Cell n) :
    tile t (i+k) = tile t k + unitScreeningGridCentre n i := by
  rw [tile,tile,grid_add]
  abel

def paidResponse [NeZero (ord)] (hm : MovingProbes m) (hc : (stageRoom).FrozenMatch)
    (hs : board.Preserved) (hj : j < endIndex) (X : Bloc) (t : UnitTorus)
    {H₁ : Set (ℕ → Ω)} (hM : MeasurableSet H₁) (hh : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (R : ℝ) {c : ℝ} (hp : 0 ≤ c) : Response (ν₀) (ord) (D₀) where
  D := board.cellScreen hj t H₁ R c
  basis := board.rowBasis hj t
  Y i z := (-normalization A (rₓ) w.2.1.2.1 X) * Move.rowValue board hj X t i z
  primitive i z := (-normalization A (rₓ) w.2.1.2.1 X) • Move.rowGradient board hj X t i z
  constant_int i k := board.screen_test hj t hM R hp k (Y:=fun _ => board.rowBasis hj t i)
    stronglyMeasurable_const (integrable_const _)
  primitive_int i k := board.screen_test hj t hM R hp k
    ((Move.primitive_strong board hj X t i).const_smul ((-normalization A (rₓ) w.2.1.2.1 X))) (projected_mem board hj X t i)
  direct_law i k := by
    let x := unitScreeningGridCentre (ord) i
    obtain ⟨π⟩ := isometric_coupling W (shiftNoise x)
    have hx : tile t i = tile t (0:C₁) + x := by simpa only [add_zero] using moved_tiles t i 0
    refine marginals π (beam_link (Y:=fun _ => board.rowBasis hj t 0)
        (board.screen_meas hj t hM R c k) stronglyMeasurable_const)
      (beam_link (Y:=fun _ => board.rowBasis hj t i)
        (board.screen_meas hj t hM R c (i+k)) stronglyMeasurable_const) ?_
    filter_upwards [board.screen_moves π hm hj hh R c (moved_tiles t i k)] with z hz
    rw [hz,board.shifted_basis hj hx]
  pair_law i k := by
    let x := unitScreeningGridCentre (ord) i
    obtain ⟨π⟩ := isometric_coupling W (shiftNoise x)
    have hx : tile t i = tile t (0:C₁) + x := by simpa only [add_zero] using moved_tiles t i 0
    let a := (-normalization A (rₓ) w.2.1.2.1 X)
    refine marginals π (beam_link (board.screen_meas hj t hM R c k)
      ((Move.primitive_strong board hj X t 0).const_smul a))
      (beam_link (board.screen_meas hj t hM R c (i+k))
        ((Move.primitive_strong board hj X t i).const_smul a)) ?_
    filter_upwards [board.screen_moves π hm hj hh R c (moved_tiles t i k),
      (travels board π hm hc (hs x π) hj.le X).shift_primitive (hj:=hj) hm hc (hs x π) hx] with z hz hu
    rw [hz,map_smul,hu]



end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end
