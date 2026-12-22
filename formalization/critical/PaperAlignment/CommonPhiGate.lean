import PaperAlignment.CommonPhiDecision

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiGateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open scoped ContinuousMap
def mask (h : PhiPlane s hₐ w) (j : ℕ) (z : Space Ω) := h.allowed.phiMask hₐ j z
def maskRate (h : PhiPlane s hₐ w) (j : ℕ) (z : Space Ω) (v : Input) (D : UnitTorusOperator) :=
  let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  let η := m.input W s.grid ⌊A⌋₊ j z
  activateRate η (m.d.spread hr (h.output j z)) (m.d.spread hr (h.outputRate j z v D))

theorem mask_eq (h : PhiPlane s hₐ w) (j : ℕ) (z : Space Ω) :
    h.mask j z = activate (m.input W s.grid ⌊A⌋₊ j z)
      (m.d.spread (Real.sqrt_pos.mpr (s.grid.pos (j+1))) ((h.node j).F z)) := by
  ext x
  exact congrArg (fun t => ψ (t + j₀ (m.input W s.grid ⌊A⌋₊ j z x)))
    (m.d.spread_eq (Real.sqrt_pos.mpr (s.grid.pos (j+1))) (h.node j) z x).symm


variable (h : PhiPlane s hₐ w) (hj : j < s.grid.k) (z : Space Ω)

include hj in
theorem output_cont (ha : ∀ n, PhiPlane s hₐ (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => (ha n).phase j z) atTop (𝓝 (h.phase j z)))
    (x : UnitTorus) :
    Tendsto (fun n => (ha n).output j z x) atTop (𝓝 (h.output j z x)) := by
  let r := Real.sqrt (s.grid.t (j+1))
  obtain ⟨hl,hu⟩ := local_pair h hj z ha ht hv
  have hc : Tendsto (fun n => (ha n).vector j z x) atTop (𝓝 (h.vector j z x)) :=
    tendsto_pi_nhds.mpr fun i => hu (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)
  have he := ((first_smooth m.H).continuous.tendsto _).comp
    ((score_smooth.continuous.tendsto _).comp hc)
  have hf := ((second_smooth (10*q.setup.δ)).continuous.tendsto _).comp
    (hl (m.width.B*r) x)
  exact he.add (((tendsto_const_nhds (x := (1:ℝ))).sub he).mul hf)

include hj in
theorem mask_chord (ha : ∀ n, PhiPlane s hₐ (a n)) (hb : ∀ n, PhiPlane s hₐ (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) D) (hs : h.Clean j z) :
    Chord θ (fun n => (ha n).mask j z) (fun n => (hb n).mask j z)
      (h.mask j z) (h.maskRate j z v D) := by
  obtain ⟨C,_,hc⟩ := node_bound h hj z ha hb ch cp
  have hd := m.d.spread_chord (Real.sqrt_pos.mpr (s.grid.pos (j+1)))
    (a := fun n => (ha n).node j) (b := fun n => (hb n).node j) (c := h.node j)
    z ch.ne (output_cont h hj z ha ch.fst cp.fst)
    (output_cont h hj z hb ch.snd cp.snd) (output_limit h hj z ha hb ch cp hs) hc
  simp_rw [PhiPlane.mask_eq]
  exact hd.activation (m.input W s.grid ⌊A⌋₊ j z)

#print axioms mask_chord
end PhiPlane
end Critical.Shield.Prescribed
end

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLevelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open scoped ContinuousMap
variable (h : PhiPlane s hₐ w)

theorem evolve (j : ℕ) (z : Space Ω) : h.phase (j+1) z = h.phase j z + phiInsert s hₐ j (h.mask j z) :=
  h.allowed.phiEvolve hₐ z j

def velocity (v : Input) (z : Space Ω) (D : UnitTorusOperator) : ℕ → UnitTorusOperator
  | 0 => D
  | j+1 => let d := velocity v z D j
           d + phiInsert s hₐ j (h.maskRate j z v d)


variable (z : Space Ω)

private theorem add_update {a b : ℕ → UnitTorusOperator} {D V : UnitTorusOperator}
    {f g : ℕ → C(UnitTorus,ℝ)} {x y : C(UnitTorus,ℝ)}
    (hh : Chord θ a b V D) (hc : Chord θ f g x y)
    (T : C(UnitTorus,ℝ) →L[ℝ] UnitTorusOperator) :
    Chord θ (fun n => a n+T (f n)) (fun n => b n+T (g n)) (V+T x) (D+T y) := by
  refine ⟨hh.ne,hh.fst.add ((T.continuous.tendsto _).comp hc.fst),
    hh.snd.add ((T.continuous.tendsto _).comp hc.snd),?_⟩
  apply (hh.vel.add ((T.continuous.tendsto _).comp hc.vel)).congr
  intro n
  rw [Function.comp_apply,map_smul,map_sub,add_sub_add_comm (a n),smul_add]

theorem velocity_chord (ha : ∀ n, PhiPlane s hₐ (a n)) (hb : ∀ n, PhiPlane s hₐ (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase 0 z) (fun n => (hb n).phase 0 z)
      (h.phase 0 z) D) (hj : j ≤ s.grid.k) (hs : ∀ i < j, h.Clean i z) :
    Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) (h.velocity v z D j) := by
  induction j with
  | zero => exact cp
  | succ k ih =>
    have hh := ih (Nat.le_of_succ_le hj) (fun l hl => hs l (Nat.lt_succ_of_lt hl))
    have hm := mask_chord h hj z ha hb ch hh (hs k (Nat.lt_succ_self _))
    rw [PhiPlane.velocity,h.evolve]
    simp_rw [fun n => (ha n).evolve k z,fun n => (hb n).evolve k z]
    exact add_update hh hm _

#print axioms velocity_chord
end PhiPlane
end Critical.Shield.Prescribed
