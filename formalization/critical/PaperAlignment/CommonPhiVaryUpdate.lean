import PaperAlignment.CommonPhiVaryBounds

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryUpdateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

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


namespace PhiPlane
variable (h : PhiPlane s hₐ w) (hj : j < s.grid.k) (z : Space Ω)
  {H : ℕ → KineticMatrix} {hH : ∀ n, matrixCube (H n) (1/8)} (hm : Approaching H Gₐ)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "αₙ" => fun n => matrixHeat (H n) (hH n)

open scoped ContinuousMap

private theorem moving_sandwich (C t : ℝ) {T : ℕ → UnitTorusOperator} {T₀ : UnitTorusOperator}
    {f : ℕ → C(UnitTorus,ℝ)} {x : C(UnitTorus,ℝ)}
    (ht : Tendsto T atTop (𝓝 T₀)) (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun n => Gauge.insertCLM C t (T n) (f n)) atTop
      (𝓝 (Gauge.insertCLM C t T₀ x)) := by
  let M := ((torusMultiplicationCLM (L := 1)).restrictScalars ℝ).comp
    (Complex.ofRealCLM.compLeftContinuousCompact UnitTorus)
  have hm : Tendsto (fun n => M (f n)) atTop (𝓝 (M x)) := (M.continuous.tendsto x).comp hf
  have ha : Tendsto (fun n => (T n).adjoint) atTop (𝓝 T₀.adjoint) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto T₀).comp ht
  exact (tendsto_const_nhds (x := ((C/t:ℝ):ℂ))).smul ((ha.mul hm).mul ht)

include hm in
theorem moving_insertion {f : ℕ → C(UnitTorus,ℝ)} {x : C(UnitTorus,ℝ)} (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun n => phiInsert s (hH n) j (f n)) atTop (𝓝 (phiInsert s hₐ j x)) := by
  let T := fun n => Phi.operator (hH n) (s.grid.pos (j+1)) s.rolling_good.2.1.1
  let T₀ := Phi.operator hₐ (s.grid.pos (j+1)) s.rolling_good.2.1.1
  obtain ⟨e,he,he'⟩ := hm
  have ht : Tendsto T atTop (𝓝 T₀) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => Phi.operator_ref (hH n) hₐ (s.grid.pos (j+1)) s.rolling_good.2.1.1
          (he' n).1 (he' n).2) ?_)
    simpa only [mul_zero] using he.const_mul (Phi.densityRate (τ / (⌊A⌋₊:ℝ)^2))
  exact moving_sandwich q.setup.M τ ht hf

include hm in
theorem moving_update {a b : ℕ → UnitTorusOperator} {D V : UnitTorusOperator}
    {f g : ℕ → C(UnitTorus,ℝ)} {x y : C(UnitTorus,ℝ)}
    (hh : Chord θ a b V D) (hc : Chord θ f g x y) :
    Chord θ (fun n => a n+phiInsert s (hH n) j (f n)) (fun n => b n+phiInsert s (hH n) j (g n))
      (V+phiInsert s hₐ j x) (D+phiInsert s hₐ j y) := by
  refine ⟨hh.ne,hh.fst.add (moving_insertion hm hc.fst),hh.snd.add (moving_insertion hm hc.snd),?_⟩
  apply (hh.vel.add (moving_insertion (hₐ:=hₐ) (hH:=hH) (s:=s) (j:=j) hm hc.vel)).congr
  intro n
  rw [map_smul,map_sub,add_sub_add_comm (a n),smul_add]

end PhiPlane
end Critical.Shield.Prescribed
