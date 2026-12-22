import Critical.SamplingForward
import Critical.LocalParam
import Critical.CollarTuned

/-! No score process, conditional density or derivative remains
to be supplied in the site comparison. -/
noncomputable section
namespace Critical.ScoreNoise.Replay
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Shield Shield.Method
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 190000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ : ℝ} {s : Setup β} {m : Method s} {r : Mesh s N τ} {j : ℕ}
  {q : Parameters} (b : Replay q m r j)
  (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  (z : UnitTorus) {R w : ℝ}

open Collar


include hp in
theorem certificate {G : KineticMatrix} (hG : matrixCube G (1/8))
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
      p.h = slide q.N ∧ 100*N ≤ p.L ∧ p.bad = ∅ ∧
      ∀ u : p.X × ℝ, Clear b.i (b.B/2) ((p.read u).2.1 0) →
      (∀ k ≤ j, ‖jitter r j q.N k (p.read u).2.1‖ ≤ 1/32) →
      m.Straight b.i r b.B b.c b.d b.a q.pos j φ z R w u.2 (slide q.N)
        (fun v => p.read (u.1,v)) := by
  let k := (r.tiles j).n
  let μ := Method.drawLaw W φ b.i z k hp R w
  let d := b.process μ Prod.snd measurable_snd W hv
  obtain ⟨f,hf,hl⟩ := b.experiment W φ t hp z hw hr he hv
  have hd' := b.regular μ Prod.snd measurable_snd W hv
  have hv' := q.variance_bound (v := precision z R w) hm hu hV
  have hn := q.pos
  let p : Parametrization (m.pairLaw W φ b.i r j t q.N p₀) :=
    Parametrization.of_process d hd' hv' (b.observe_measurable W hf) hl
      MeasurableSet.empty (slide_pos hn) (Constants.slide_ok q.large)
      (by positivity) hA
  exact ⟨p,rfl,le_rfl,rfl,b.forward W φ z hG ha hg hk fit good hj hd hb hc hh he f⟩

end Critical.ScoreNoise.Replay
