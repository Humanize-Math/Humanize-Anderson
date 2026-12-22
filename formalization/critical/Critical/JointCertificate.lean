import Critical.JointNoise
import Critical.SamplingForward
import Critical.LocalParam
import Critical.CollarTuned
import Critical.CollarProcess
import Critical.LocalBasis

/-! A common-law lift of the actual one-dimensional certificate. The
readout of the ordinary pair is an exact projection of the full tape. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def Projected {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (i : Cutoff)
    {β N τ : ℝ} {s : Setup β} (m : Method s) (r : Mesh s N τ)
    (j : ℕ) (t : Fin (r.tiles j).n) (n : ℝ)
    {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1) (p : Parametrization (m.pairLaw W φ i r j t n p₀)) :
    Prop :=
  letI : MeasurableSpace p.X := p.space
  ∃ π : p.X × ℝ → World j (r.tiles j).n, Measurable π ∧
    p.ν.map π = (m.world W φ i r j n hp).val ∧ project t ∘ π = p.read

end Critical.Shield.Method

namespace Critical.ScoreNoise.Replay
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Shield Shield.Method
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ : ℝ} {s : Setup β} {m : Method s} {r : Mesh s N τ} {j : ℕ}
  {q : Parameters} (b : Replay q m r j)
  (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  (z : UnitTorus) {R w : ℝ}

open Collar

include hp in
theorem joint_parametrization {G : KineticMatrix} (hG : matrixCube G (1/8))
    (ha : b.a = matrixHeat G hG) (hg : b.d.D = (matrixKinetic G hG).D)
    (hk : Seed.Principal b.d) (fit : Fits s N q.N m.width.B) (good : s.Good N q.N)
    (hj : j < r.k) (hd : q.δ/2 ≤ 10*s.δ)
    (hb : 0 < b.B) (hc : τ*(|b.c-1| + b.B/b.i.ε^2) ≤ 1/8)
    (hh : q.rate*r.t (j+1)*(q.operatorRate*slide q.N) ≤ 1/32)
    (he : b.profile = φ.coordinateProfile b.i.positive (direction z R w))
    (hw : 0 < w) (hr : 0 < R)
    (hv : precision z R w ≠ 0) (hV : (precision z R w:ℝ)⁻¹ ≤ q.C*q.N^7)
    (hm : ((j+1:ℕ):ℝ) ≤ q.C*q.N) (hu : q.g ≤ q.C)
    (hA : 2*(q.variance:ℝ)+100*N+1 ≤ q.N^8) :
    ∃ p : Parametrization (m.pairLaw W φ b.i r j t q.N p₀),
      m.Projected W φ b.i r j t q.N hp p ∧ p.h = slide q.N ∧ 100*N ≤ p.L ∧ p.bad = ∅ ∧
      ∀ u : p.X × ℝ, Clear b.i (b.B/2) ((p.read u).2.1 0) →
      (∀ k ≤ j, ‖jitter r j q.N k (p.read u).2.1‖ ≤ 1/32) →
      m.Straight b.i r b.B b.c b.d b.a q.pos j φ z R w u.2 (slide q.N)
        (fun v => p.read (u.1,v)) := by
  let k := (r.tiles j).n
  let μ := Method.drawLaw W φ b.i z k hp R w
  let d := b.process μ Prod.snd measurable_snd W hv
  obtain ⟨π,f,hπ,hf,hmap,heq,hl⟩ := b.joint_experiment W φ t hp z hw hr he hv
  have hd' := b.regular μ Prod.snd measurable_snd W hv
  have hv' := q.variance_bound (v := precision z R w) hm hu hV
  have hn := q.pos
  let p : Parametrization (m.pairLaw W φ b.i r j t q.N p₀) :=
    Parametrization.of_process d hd' hv' (b.observe_measurable W hf) hl
      MeasurableSet.empty (slide_pos hn) (Constants.slide_ok q.large)
      (by positivity) hA
  exact ⟨p,⟨π,hπ,hmap,heq⟩,rfl,le_rfl,rfl,b.forward W φ z hG ha hg hk fit good hj hd hb hc hh he f⟩

end Critical.ScoreNoise.Replay

namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup) (r : Mesh q.setup N (micro L B i))
  (c : ℝ) (hn : 0 < n)
  (j : ℕ) (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  {G : KineticMatrix} (hG : matrixCube G (1/8))

open Collar


theorem joint_certificate (hl : 0 ≤ L) (hb : 0 < B) (hg : Collar.Grid q m φ N i n L B)
    (basis : m.ReadyBasis φ L B) (hk : Principal (matrixKinetic G hG))
    (hm : |c-1| ≤ L/i.ε^2) (hj : j < r.k)
    (e : Constants m (enlarge (m.separation φ L B))) (ht : e.tuned n)
    {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1) (t : Fin (r.tiles j).n) :
    ∃ p : Parametrization (m.pairLaw W φ i r j t n p₀),
      m.Projected W φ i r j t n hp p ∧ p.h = slide n ∧ 100*N ≤ p.L ∧ p.bad = ∅ ∧
      ∀ u : p.X × ℝ, Clear i (B/2) ((p.read u).2.1 0) →
      (∀ k ≤ j, ‖jitter r j n k (p.read u).2.1‖ ≤ 1/32) →
      m.Straight i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j φ
        ((r.tiles j).center t) (m.lineRadius φ i r n j) (Real.sqrt (r.t (j+1)/2))
        u.2 (slide n) (fun v => p.read (u.1,v)) := by
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let z := (r.tiles j).center t
  let w := Real.sqrt (r.t (j+1)/2)
  let R := m.lineRadius φ i r n j
  let b := e.actual m φ i r j hl hb hg hj basis.normalized z c d a 0
  have hc : micro L B i*(|c-1| + B/i.ε^2) ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) (micro_pos hl hb i).le).trans
      (micro_bound hl hb i)
  have hd : (e.pars hg.rate.large (r.pos (j+1))).δ/2 ≤ 10*q.setup.δ := by
    change 20*q.setup.δ/2 ≤ _
    exact le_of_eq (by ring)
  obtain ⟨hv,hV⟩ := e.precision m φ i r j hg.rate.large z
  obtain ⟨hs,hA⟩ := ht hg.rate.large (r.pos (j+1))
  have hR : 0 < R := Constants.line_pos m φ i r j hn
  have hw : 0 < w := Real.sqrt_pos.mpr (half_pos (r.pos _))

  exact b.joint_parametrization W φ t hp z hG rfl rfl hk hg.fits hg.good hj hd hb hc
    hs (R := R) (w := w) rfl hw hR hv hV (e.total i r j hg.rate.large hg.low hj)
    (le_trans (by norm_num : (1:ℝ) ≤ 2) e.scale) (hA N hg.low)

end Critical.Shield.Method
