import PaperAlignment.CommonPhiMicroFace

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMicroLayerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

open Gauge.Shot (channel)
variable {κ C η : ℝ}


open Micro
local notation "c₀" => cutoffGreenSymbol (a.grid.t (j+1)) 1

theorem price_jump :
    let M := q.setup.M
    let d := (δ₀)
    let c := (c₀)
    d*c^2*h.barePrice (j+1) ≤ (d+4*M)*c^2*h.barePrice j +
      (2*d+8*M)*(readMode (h.faceMean hj.le (arcEnd a j))-c) -
      (2*d+4*M)*(readMode (h.faceMean hj (arcStart a (j+1)))-c) := by
  let d := (δ₀)
  let Y := h.faceValue hj.le (arcEnd a j)
  let Z := h.faceValue hj (arcStart a (j+1))
  let s := -a.grid.logPoint (j+1)
  let g := m.rawRule W a.grid (α₀) (⌊n⌋₊:ℝ)
  let hn := a.rolling_good.2.1.1
  let b := h.allowed.base
  obtain ⟨hG,hs⟩ := h.allowed.phiSymbol hₐ j
  have ht := end_time hj
  let C := cutoffGreenSymbol (time s) 1
  intro M d₀ c
  have hc : c = C := by unfold C s; rw [ht]
  rw [hc]
  refine integrate_step (δ:=d) (M:=M) (c:=C) (h.face_integrable hj.le _)
    (h.face_integrable hj _) (h.bare_integrable hj.le) (h.bare_integrable hj) ?_
  intro y
  let V := Phi.change g a.grid hₐ hn b (restore W y) j
  have hv : Added V.U (time s) V.M := by
    unfold s
    rw [ht]
    exact Micro.insertion V (a.grid.pos _) (Phi.correction_bound g a.grid hₐ hn b (restore W y) j)
  have he : Z.bare.V y = Y.bare.V y + V.U := rfl
  have hd : Z.bare.ref.D = Y.bare.ref.D := rfl
  exact jump_apply Y y hG hs Z q.setup.nonneg hv he hd

theorem price_second :
    let d := (δ₀)
    let c := (c₀)
    d * readMode (h.faceSecond hj) ≤ d*c^2 +
      ((τ)+2*d*c) * (readMode (h.faceMean hj.le (arcEnd a j))-c) +
      (τ)*c^2*h.barePrice j := by
  let Y := h.faceValue hj.le (arcEnd a j)
  obtain ⟨hG,hs⟩ := h.allowed.phiSymbol hₐ j
  intro d c
  have hi := h.faceSecond_integrable hj
  have he : h.inverseAt hj = Y.resolved := h.inverseAt_eq hj
  unfold faceSecond
  rw [he] at hi ⊢
  refine integrate_second (δ:=d) (t:=(τ)) (c:=c) (h.face_integrable hj.le _) hi
    (h.bare_integrable hj.le) ?_
  intro y
  have hh := second_apply Y y hG hs
  have ht : time (-(arcEnd a j).val) = (τ) := end_time hj
  rw [ht] at hh
  exact hh

end PhiPlane
end Critical.Shield.Prescribed
