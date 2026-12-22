import Critical.ScoreBasis
import Critical.NodeCount
import FixedMass.Talenti

/-! Simultaneous detection in T:prefix (iii), including equality at the
Rayleigh threshold. We keep both the physical symbol and the actual
symbol used for the decisions, which can differ on a matrix window. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}

def Detector (a : Course (Space Ω) m) (j : ℕ)
    (b : RealAxis.HeatSymbol) (ω : Space Ω) (y : UnitTorus) : Prop :=
  let t := a.r.t (j+1)
  let r := Real.sqrt t
  let D := (m.probes r).run (a.pre j) b t (m.C*⌊a.i.length⌋₊*r) ω y
  Screen.rayleigh b (Screen.form ((a.pre j).A ω)) t (testing (m.width.B*r) y)
    ≤ 6*(10*q.setup.δ) → ∀ᶠ u in 𝓝 D, first m.H u = 1

def Detects (a : Course (Space Ω) m) (k : ℕ) (ω : Space Ω) : Prop :=
  ∀ j < k, ∀ y, Detector a j a.a ω y ∧
    Detector a j (Frozen.pick (mul_pos (by norm_num) q.setup.pos) q.setup.small a.a) ω y

private theorem fired {H x : ℝ} (hh : 0 < H) (h : 2*H < x) :
    ∀ᶠ t in 𝓝 x, first H t = 1 :=
  (eventually_gt_nhds h).mono fun _ ht => first_on hh ht.le

theorem Row.detect {v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
    {ω : Space Ω} (h : ω ∉ (row v).failures (Shield.Frozen.margin m.H))
    (y : UnitTorus) (hy : dist y v.site.z ≤ Real.sqrt (v.p.r.t (v.j+1))) :
    Detector v.p v.j v.p.a ω y ∧
      Detector v.p v.j (Frozen.pick (mul_pos (by norm_num) q.setup.pos) q.setup.small v.p.a)
        ω y := by
  let δ := 10*q.setup.δ
  let t := v.p.r.t (v.j+1)
  let r := Real.sqrt t
  let b := v.p.pre v.j
  let R := m.C*⌊v.p.i.length⌋₊*r
  let w := m.width.B*r
  let S := (m.probes r)
  have hd : 0 < δ := mul_pos (by norm_num) q.setup.pos
  have ht : 0 < t := v.p.r.pos _
  have hh := m.pos
  have hg : Screen.Lower v.p.a (Screen.form (b.A ω)) t δ := ((row v).spot ω).gap
  have high (hr : Screen.rayleigh v.p.a (Screen.form (b.A ω)) t (testing w y) ≤ 7*δ) :
      2*Frozen.margin m.H < S.run b v.p.a t R ω y :=
    lt_of_not_ge fun he => h ⟨y,hy,hr,he⟩
  constructor
  · intro h₁
    refine fired hh (lt_of_le_of_lt ?_ (high (h₁.trans (show 6*δ ≤ 7*δ by linarith only [hd]))))
    unfold Frozen.margin
    linarith
  · intro h₁
    have hr : Screen.rayleigh v.p.a (Screen.form (b.A ω)) t (testing w y) ≤ 7*δ := by
      apply le_of_not_gt
      intro hdark
      have hb := (Frozen.above hd q.setup.small v.p.a).ray ht (by positivity)
        (show 7*δ ≤ _ from hdark.le)
      exact (not_le_of_gt (show 6*δ < 7*δ by linarith)) (hb.trans h₁)
    apply fired hh
    apply lt_of_not_ge
    intro hbad
    change S.run b (Frozen.pick hd q.setup.small v.p.a) t R ω y ≤ 2*m.H at hbad
    refine (not_le_of_gt (high hr)) (score_upper _ fun i => ?_)
    refine (Frozen.compare_reading v.p.a hd q.setup.small ht hg (testing R y)
      (S.p i y)).trans ?_
    unfold Frozen.margin
    linarith only [hbad,S.test b (Frozen.pick hd q.setup.small v.p.a) t R (ω:=ω) (y:=y) i]

theorem physicalCounts (ha : a.Origin W φ L B) (hK : |q.setup.loss.K| ≤ a.i.length) :
    (a.r.k : ℝ) ≤ Real.exp (5*a.i.length) ∧
      ∀ j < a.r.k, ((a.r.tiles j).n:ℝ) ≤ Real.exp (5*a.i.length) := by
  obtain ⟨N,i,c,x,G,hG,hn,r,fit,start,hh,hm,hx,rfl⟩ := ha
  have hn : 0 ≤ N := by linarith only [start.high,i.length_pos]
  constructor
  · refine r.count.trans ((mul_le_mul ((le_abs_self _).trans hK) start.low
      hn i.length_pos.le).trans ?_)
    change i.length*i.length ≤ Real.exp (5*i.length)
    have hz := Real.add_one_le_exp (5*i.length/2)
    rw [show 5*i.length = 5*i.length/2+5*i.length/2 by ring,Real.exp_add]
    exact mul_self_le_mul_self i.length_pos.le (by linarith only [hz,i.length_pos])
  · exact fun j hj => cell_count r j hj start.hl start.hb start.low hn start.offset q.setup.short

end Critical.Shield.Alarm.Selection