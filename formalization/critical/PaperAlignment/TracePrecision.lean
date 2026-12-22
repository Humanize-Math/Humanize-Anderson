import Critical.SamplingCertificate
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology Shield Seed ScoreNoise
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 570000

variable {β N n L B : ℝ} {q : Plan β} (m : Method q.setup)
  (φ : UnitTorusMollifier) (i : Cutoff) (r : Mesh q.setup N (micro L B i))
  (j : ℕ)
namespace Constants
variable {m} {J : ℝ} (p : Constants m J)

def tunedFor (D n : ℝ) : Prop :=
  ∀ (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t),
    let x := p.pars hn ht
    x.rate*t*(x.operatorRate*slide n) ≤ 1/32 ∧
    ∀ N : ℝ, N ≤ 2*n → 2*(x.variance:ℝ)+D*N+1 ≤ n^8

theorem tuning_for {D : ℝ} (hd : 0 ≤ D) : ∀ᶠ n in atTop, p.tunedFor D n := by
  let a := (p.pars (n := 1) le_rfl (t := 1) zero_lt_one).rate
  let C := p.C + 16*a^2*p.C^9
  filter_upwards [eventually_ge_atTop (32*(a*p.C)),eventually_ge_atTop (2*C+2*D+1)] with n ha hc
  intro hn t ht x
  have hn' := zero_lt_one.trans_le hn
  constructor
  · have hs : x.rate*t*(x.operatorRate*slide n) = a*p.C/(n^8) := by
      change a*t*((p.pars hn ht).operatorRate*_) = _
      rw [p.operator_rate,slide]
      field_simp
      ring
    rw [hs,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [ha,le_self_pow₀ hn (show 8 ≠ (0:ℕ) by decide)]
  intro N hN
  change 2*(C*n^7)+D*N+1 ≤ n^8
  have hh : n ≤ n^7 := le_self_pow₀ hn (by decide)
  have hk : D*N ≤ D*(2*n^7) := mul_le_mul_of_nonneg_left (by linarith only [hN,hh]) hd
  linarith only [hk,hh,hn,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ n^7)]


end Constants
end Critical.Collar

namespace Critical.ScoreNoise.Replay
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Shield Shield.Method
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ : ℝ} {s : Setup β} {m : Method s} {r : Mesh s N τ} {j : ℕ}
  {q : Parameters} (b : Replay q m r j)
  (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  (z : UnitTorus) {R w : ℝ}

open Collar


include hp in
theorem certificate_at {D : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
    (ha : b.a = matrixHeat G hG) (hg : b.d.D = (matrixKinetic G hG).D)
    (hk : Seed.Principal b.d) (fit : Fits s N q.N m.width.B) (good : s.Good N q.N)
    (hj : j < r.k) (hd : q.δ/2 ≤ 10*s.δ)
    (hb : 0 < b.B) (hc : τ*(|b.c-1| + b.B/b.i.ε^2) ≤ 1/8)
    (hh : q.rate*r.t (j+1)*(q.operatorRate*slide q.N) ≤ 1/32)
    (he : b.profile = φ.coordinateProfile b.i.positive (direction z R w))
    (hw : 0 < w) (hr : 0 < R)
    (hv : precision z R w ≠ 0) (hV : (precision z R w:ℝ)⁻¹ ≤ q.C*q.N^7)
    (hm : ((j+1:ℕ):ℝ) ≤ q.C*q.N) (hu : q.g ≤ q.C)
    (hA : 2*(q.variance:ℝ)+D*N+1 ≤ q.N^8) :
    ∃ p : Parametrization (m.pairLaw W φ b.i r j t q.N p₀),
      p.h = slide q.N ∧ D*N ≤ p.L ∧ p.bad = ∅ ∧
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
