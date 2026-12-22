import PaperAlignment.CommonPhiVaryResolve

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryOuterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ


open RealAxis.HeatSymbol Method.Vary.Lens Method.Vary.Lens.Annular
namespace Exposure
variable {H : ℕ → KineticMatrix} {hH : ∀ n, matrixCube (H n) (1/8)} (hm : PhiPlane.Approaching H Gₐ)
  {Z : Type} [MeasurableSpace Z] {σ : ℝ} (y₀ : Exposure Z hₐ t δ) (z : Z)
  (p l : ∀ n, Exposure Z (hH n) t δ)
local notation "αₙ" => fun n => matrixHeat (H n) (hH n)
local notation "α₀" => matrixHeat Gₐ hₐ

local notation "F" => RealAxis.HeatSymbol.F α₀ t
private theorem fixed_slope (hs : 0 < σ) (T : Operator) :
    fderiv ℝ (out hₐ t σ) (y₀.resolved z) T =
      -(out hₐ t σ (y₀.resolved z) * (-(F*T*F)) * out hₐ t σ (y₀.resolved z)) := by
  let c := y₀.resolved z
  have he : Pin.shift c T 0 = c := by simp [Pin.shift]
  have hl : HasDerivAt (fun r => raw α₀ t (Pin.shift c T r)) (-(F*T*F)) 0 :=
    ((((Pin.shift_deriv c T).sub_const ((α₀).shortGreen t)).const_mul F).mul_const F).neg
  have hh : HasFDerivAt (out hₐ t σ) (fderiv ℝ (out hₐ t σ) (y₀.resolved z)) (Pin.shift c T 0) := by
    rw [he];exact ((outer_smooth y₀ hs z).differentiableAt le_rfl).hasFDerivAt
  have h₀ := outer_unit y₀ hs z
  have hg := ((smooth h₀).differentiableAt le_rfl).hasFDerivAt
  have hr : HasFDerivAt (green (principal (matrixKinetic Gₐ hₐ) - (Complex.I*(σ:ℂ)) • free.G) 0)
      (fderiv ℝ (green (principal (matrixKinetic Gₐ hₐ) - (Complex.I*(σ:ℂ)) • free.G) 0) (raw α₀ t (y₀.resolved z)))
      (raw α₀ t (Pin.shift c T 0)) := by rw [he];exact hg
  have hq := hr.comp_hasDerivAt 0 hl
  change HasDerivAt (out hₐ t σ ∘ Pin.shift c T) _ _ at hq
  have hu := (hh.comp_hasDerivAt 0 (Pin.shift_deriv c T)).unique hq
  rw [hu,derivative h₀,out]

include hm in
theorem moving_raw {a b : ℕ → Operator} {D V : Operator} (hc : Chord θ a b V D) :
    Chord θ (fun n => raw (matrixHeat (H n) (hH n)) t (a n))
      (fun n => raw (matrixHeat (H n) (hH n)) t (b n)) (raw (α₀) t V) (-(F*D*F)) := by
  have hf := hm.factor_limit (hH:=hH) (hₐ:=hₐ) t
  have hg := hm.short_limit (hH:=hH) (hₐ:=hₐ) t
  refine ⟨hc.ne,((hf.mul (hc.fst.sub hg)).mul hf).neg,
    ((hf.mul (hc.snd.sub hg)).mul hf).neg,?_⟩
  apply ((hf.mul hc.vel).mul hf).neg.congr
  intro n
  rw [raw,raw,neg_sub_neg,←sub_mul,←mul_sub,sub_sub_sub_cancel_right,
    show b n - a n = -(a n-b n) from (neg_sub _ _).symm,mul_neg,neg_mul,
    smul_neg,←smul_mul_assoc,←mul_smul_comm]

include hm in
theorem moving_outer (hs : 0 < σ) {a b : ℕ → Operator} {D : Operator}
    (hc : Chord θ a b (y₀.resolved z) D) :
    Chord θ (fun n => out (hH n) t σ (a n)) (fun n => out (hH n) t σ (b n))
      (out hₐ t σ (y₀.resolved z)) (fderiv ℝ (out hₐ t σ) (y₀.resolved z) D) := by
  let P (n : ℕ) := principal (matrixKinetic (H n) (hH n)) - (Complex.I*(σ:ℂ)) • free.G
  let P₀ := principal (matrixKinetic Gₐ hₐ) - (Complex.I*(σ:ℂ)) • free.G
  have ht : Tendsto P atTop (𝓝 P₀) := (hm.principal_limit).sub_const _
  have hp : Chord θ P P P₀ 0 := ⟨hc.ne,ht,ht,by simp only [sub_self,smul_zero]; exact tendsto_const_nhds⟩
  have hg := PhiPlane.moving_denominator hp
    (moving_raw (hH:=hH) (hₐ:=hₐ) (t:=t) hm hc) (tendsto_const_nhds (x:=(0:Operator)))
  have he := PhiPlane.moving_inverse (y₀.outer_unit hs z) hg
  rw [fixed_slope y₀ z hs]
  simp only [zero_add,out,Annular.green,mul_assoc,P,P₀] at he ⊢
  exact he

end Exposure
end Critical.Shield.Prescribed
