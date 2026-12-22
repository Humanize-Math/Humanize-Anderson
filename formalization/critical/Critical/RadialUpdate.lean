import Critical.RadialDecision
import Critical.RadialConvolution

/-! Continuity in mass survives the full insertion, by the causal
identity for the mask and the fixed heat operator at this step. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open scoped FixedMass InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

namespace VaryMass
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ n B L : ℝ} {s : Setup β} (m : Method s)
  {G : KineticMatrix} (hG : matrixCube G (1/8))
  (r : Mesh s N τ) (hn : 0 < n) (a : RealAxis.HeatSymbol)
  {D : Set ℝ} {i : Cutoff} {j : ℕ}

open Method

theorem initial_cont (B : ℝ) (i : Cutoff) (d : Kinetic) (z : Space Ω) :
    Continuous (fun c => (sample φ (Seed.copy W 0) B i c d).V z) := by
  have hc : Continuous (fun c : ℝ => ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const)
  exact (torusMultiplicationCLM.continuous.comp (continuous_const.sub hc)).neg

theorem amplitude_cont (n : ℝ) (j : ℕ) {b : ℝ → Sample (Space Ω)} (z : Space Ω)
    (he : ∀ x ∈ D, ∀ y ∈ D, (b x).ref.D = (b y).ref.D)
    (hc : ContinuousOn (fun x => (b x).V z) D)
    (hg : ∀ x ∈ D, Screen.Lower a (Screen.form ((b x).A z)) (r.t (j+1)) (10*s.δ)) :
    ContinuousOn (fun x => m.amplitude W r a n j (b x) z) D := by
  refine mask_cont (fun x => m.test r a n j (b x)) m.d
    (Real.sqrt_pos.mpr (r.pos (j+1))) (m.input W r n j) z ?_
  intro y
  let hd := mul_pos (by norm_num : (0:ℝ) < 10) s.pos
  have hr := decide_cont (a := sensorRef s a) (m.probes (Real.sqrt (r.t (j+1)))) (r.pos (j+1))
    (m.width.B*Real.sqrt (r.t (j+1))) (m.C*n*Real.sqrt (r.t (j+1))) m.H (10*s.δ)
    hd z he hc (fun x hx => (Frozen.above hd s.small a).lower (r.pos _) (hg x hx)) y
  exact hr.congr (fun x hx => congrFun (m.test_on_gap r a n j (b x) z (hg x hx)) y)

def phase (f : Rule (Space Ω)) (d : Sample (Space Ω)) (j : ℕ) :=
  (((f.flow r hn d).layer d j).start)

theorem evolve (f : Rule (Space Ω)) (d : ℝ → Sample (Space Ω)) (j : ℕ) (z : Space Ω) :
    ∃ T : UnitTorusOperator, ∀ x, (phase r hn f (d x) (j+1)).V z =
      (phase r hn f (d x) j).V z + Screen.correction s.M (r.t (j+1)) T
        (Screen.multiplication (f.m j (phase r hn f (d x) j) z)) := by
  refine ⟨((f.flow r hn (d 0)).layer (d 0) j).Φ,?_⟩
  intro x
  unfold phase
  rw [← f.change r hn (d x) j z]
  rfl

theorem phases (d : ℝ → Sample (Space Ω)) (z : Space Ω)
    (he : ∀ x ∈ D, ∀ y ∈ D, (d x).ref.D = (d y).ref.D)
    (hc : ContinuousOn (fun x => (d x).V z) D)
    (hg : ∀ x ∈ D, ∀ l < r.k, Screen.Lower a
      (Screen.form ((phase r hn (m.rule W r a n) (d x) l).A z)) (r.t (l+1)) (10*s.δ))
    (hj : j ≤ r.k) :
    ContinuousOn (fun x => (phase r hn (m.rule W r a n) (d x) j).V z) D := by
  let f := m.rule W r a n
  induction j with
  | zero => exact hc
  | succ j ih =>
    let b (x) := phase r hn f (d x) j
    have hu : ContinuousOn (fun x => (b x).V z) D := ih (Nat.le_of_succ_le hj)
    have hh (x) : (b x).ref = (d x).ref := f.principal r hn (d x) j
    have ha := amplitude_cont W m r a n j z (b := b) (D := D)
      (fun x hx y hy => by rw [hh,hh]; exact he x hx y hy) hu (fun x hx => hg x hx j hj)
    obtain ⟨T,ht⟩ := evolve r hn f d j z
    have hk : ContinuousOn (fun x => Screen.multiplication (f.m j (b x) z)) D :=
      multiplication_cont.comp_continuousOn ha
    have hT : Continuous (fun K => Screen.correction s.M (r.t (j+1)) T K) := by
      unfold Screen.correction
      fun_prop
    exact (hu.add (hT.comp_continuousOn hk)).congr (fun x _ => ht x)

end VaryMass
end Critical.Shield
