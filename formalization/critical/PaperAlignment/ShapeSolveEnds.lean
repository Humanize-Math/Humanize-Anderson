import PaperAlignment.ShapeSolveAgenda
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance solveEndsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {L : ℝ} {hL : 0 < L}

variable {base : Frame} {x z : Place} {C e b s : ℝ} {K : ℝ}

open RealAxis Shield Shield.Method Shield.Method.Vary
variable {β N B D : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {F : ShapeGauges W φ ψ m D L}
local notation "Input" => ℝ × Body × Body
local notation "Coord" => Set.Icc (0:ℝ) 1
open Tangent Tangent.Radii Gauge.Shot ShapeGauges
open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "Op" => UnitTorusOperator
variable {τ α H : ℝ} {w : Place}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
variable [StandardBorelSpace Ω] [Nonempty Ω]
open Gauge MeanPath Alarm
variable {J R M : ℝ} {h : w.1 ∈ Icc (0:ℝ) 1}

open Tangent.Match.ShapeSolve
variable (board : Board (F.pinned ⟨w.1,h⟩) (input L w) L τ M)
local notation "sensor₀" => shapeSensor board.room board.fit board.small (upperValue board)

def StartEntry (K : ℝ) : Prop :=
  let g := w.2.2.1
  Entry (sensor₀).rows (Real.exp L) (K*(g^2)^2) (K/200*g^2)

def StartPrices (K : ℝ) (hr : Regime C L τ) (hg : 0 < w.2.2.1)
    (hq : w.2.2.1^2 * L ≤ 64) : Prop :=
  let g := w.2.2.1
  let p := (hr.geometry board.fit hg hq).budget hr.ready
  ∀ a b Y, Centered (sensor₀).rows (Real.exp L) (K*(g^2)^2) (K/200*g^2) a b Y →
    (sensor₀).Initial p (g*L^(-1/50:ℝ)) a b Y

def MotionPrices (K c M' : ℝ) (hr : Regime C L τ) (hg : 0 < w.2.2.1)
    (hq : w.2.2.1^2 * L ≤ 64) : Prop :=
  Work board .moved K 0 0 hr hg hq ∧ Work board .drift K 0 0 hr hg hq ∧
  Work board .jump K 0 0 hr hg hq ∧ Work board .rows K c M' hr hg hq

def InitialRows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (D J C K τ M : ℝ) :=
  ∀ᶠ L in atTop, ∀ {F : ShapeGauges W φ ψ m D L} {r₀ : Icc (0:ℝ) 1} {x : Body}
    (d : Board (F.pinned r₀) (-L,x,0) L τ M)
    (hr : Regime C L τ) (hg : 0 < x.2.1) (hq : x.2.1^2 * L ≤ 64),
    (-L,x,0) ∈ Plate β J L →
    d.room.self_of_nhds.Activation (F.grid.firstFace (Real.log (Tangent.Radii.radius L L τ 0)))
      (Real.exp (-β*L)) →
    (ν₀).real (d.room.self_of_nhds.safe
      (F.grid.firstFace (Real.log (Tangent.Radii.radius L L τ 0))))ᶜ ≤ Real.exp (-100*L) →
    let g := x.2.1
    let d₀ := shapeSensor d.room d.fit d.small (upperValue d)
    let p := (hr.geometry d.fit hg hq).budget hr.ready
    Entry d₀.rows (Real.exp L) (K*(g^2)^2) (K/200*g^2) ∧
      ∀ a b Y, Centered d₀.rows (Real.exp L) (K*(g^2)^2) (K/200*g^2) a b Y →
        d₀.Initial p (g*L^(-1/50:ℝ)) a b Y

theorem tangent_at_board (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (D : ℝ)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ L in atTop, ∀ {F : ShapeGauges W φ ψ m D L} {w : Place} {h : w.1 ∈ Icc (0:ℝ) 1}
      {τ M : ℝ} (d : Board (F.pinned ⟨w.1,h⟩) (input L w) L τ M)
      {c M' c' D' J R C K : ℝ},
      Board.Reachable q L D τ c' D' → MovingProbes m →
      input L w ∈ Plate β J L → 10*R ≤ Cubic.allowanceScale L →
      Through ((F.pinned ⟨w.1,h⟩).rolling (- -L) w.2) P (-L/100) (2*R) →
      Cubic.LargeScale L → Cubic.Afford L → τ ≤ 1/400000 →
      Board.PointRoom L → 1 ≤ C → Reading.charge ≤ C → 0 ≤ K → K ≤ Real.exp L →
      Match.ShapeSolve.price C K ≤ L → (F.pinned ⟨w.1,h⟩).FreeLevel w.2 →
      (∀ {p : Tangent.Budget} {Z a b : ℝ} {Y : MatrixData}, p.g = w.2.2.1 →
        MarkedBlocks d p Z a b Y c M' → MeasuredBlocks d p Z a b Y c' D') →
      ∀ (hr : Regime C L τ) (hg : 0 < w.2.2.1), w.2.2.1 ≤ 1 →
      ∀ hq : w.2.2.1^2 * L ≤ 64, StartEntry d K → StartPrices d K hr hg hq →
      MotionPrices d K c M' hr hg hq → tangent F C K w h hu := by
  filter_upwards [physical_direction W φ ψ m D]
    with L ha F w h τ M d c M' c' D' J R C K hx hm hp hR hv hl hf ht hpt hc hd hK
      he hP hfree hconv hr hg hgu hq hentry hstart hmotion
  have hL : L ≤ -(input L w).1 := (neg_neg L).ge
  have hq' : (input L w).2.1.2.1^2 * (-(input L w).1) ≤ 64 := by
    change w.2.2.1^2 * (- -L) ≤ 64
    rwa [neg_neg]
  have hB : Real.exp L ≤ Real.exp (-(input L w).1) := Real.exp_le_exp.mpr hL
  have hg' : w.2.2.1 ^ 2 ≤ 1 := pow_le_one₀ hg.le hgu
  have hb₀ : K*(w.2.2.1^2)^2 ≤ Real.exp L :=
    (mul_le_of_le_one_right hK (pow_le_one₀ (sq_nonneg _) hg')).trans he
  have hY₀ : K/200*w.2.2.1^2 ≤ Real.exp L :=
    (mul_le_of_le_one_right (by positivity : 0 ≤ K/200) hg').trans
      ((by linarith only [hK] : K/200 ≤ K).trans he)
  obtain ⟨v,hvel,hU⟩ := ha d hL hx hm hp hR hv hl hf ht hpt hc hd hK hB hP hr hg hgu hq'
    hentry (by
      intro a b Y hh
      refine ⟨hstart a b Y hh,hconv rfl ?_⟩
      have hinit := hstart a b Y hh
      obtain ⟨hmoved,hdrift,hjump,hrows⟩ := hmotion
      intro x X j hj H
      let d₀ := shapeSensor d.room d.fit d.small (upperValue d)
      have hd' : ‖Vary.forward (Tangent.Radii.radius L L τ 0) w.2.2.1 X‖ ≤
          Real.exp (13*L)*H :=
        shape_request d hr hg hq hh.scalar (hh.variance.trans hb₀)
          (hh.kinetic.trans hY₀) d₀ x hj.le
      refine ⟨hrows a b Y hh hinit x j hj hd',?_⟩
      by_cases hX : X = 0
      · have hz := physical_idle d hj hr w.2.2.1 H
        rw [← hX] at hz
        exact hz
      have hmem := physical_admissible d hj hr X
      exact ⟨fun y => ⟨hmem.free y,hmoved a b Y hh hinit x j hj hd' hX y⟩,
        fun y => ⟨hmem.green y,hdrift a b Y hh hinit x j hj hd' hX y⟩,
        fun y => ⟨hmem.insertion y,hjump a b Y hh hinit x j hj hd' hX y⟩⟩)
  simp only [input,neg_neg] at hvel
  exact ⟨d.room,board_terminal_safe d hfree,L,τ,d.fit,upperValue d,v,hvel,
    _,_,_,shapeMotion d le_rfl _,hU⟩

#print axioms tangent_at_board

end Sweep
end Critical.Shape
end
