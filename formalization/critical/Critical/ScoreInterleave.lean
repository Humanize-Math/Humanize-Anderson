import Critical.ScoreBands
import Critical.ScoreMigration

/-! All mesh times between the microscopic and final cutoffs can be
placed inside a prescribed neighbourhood of zero. Interlacing then
preserves failures for every table with unbounded length. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {D₀ : ℝ} {hb : 0 ≤ D₀} {d : Direct.List} {i : ℕ}

def Returns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J T : ℝ) (rates : Contact.Rates)
    (F : ℝ → Probes) : Prop :=
  ∀ n : ℕ, ∃ v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B),
    n ≤ v.p.i.length ∧ Broken W φ m L B J T rates v ∧
      ∀ z, (v.site.window z).probes = F (Real.sqrt v.time)

private theorem shrink
    {v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
    (b : ℝ) (hb : Real.exp (-(β/2)*v.p.i.length) ≤ b) :
    ∃ a : ℝ, 0 < a ∧ ∀ j < v.p.r.k, Real.sqrt (v.p.r.t (j+1)) ∈ Icc a b := by
  refine ⟨Real.sqrt (v.p.r.t 0), Real.sqrt_pos.mpr (v.p.r.pos _),?_⟩
  intro j hj
  refine ⟨Real.sqrt_le_sqrt (v.p.r.increasing (Nat.zero_le _) hj),?_⟩
  have hh := v.allowed.high
  have ht := (v.p.r.last _ hj).trans (Real.exp_le_exp.mpr
    (show -2*β*v.p.N ≤ 2*(-(β/2)*v.p.i.length) by
      linarith only [mul_le_mul_of_nonneg_left hh q.setup.beta.le]))
  rw [two_mul,Real.exp_add] at ht
  exact (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,by rw [sq]; exact ht⟩).trans hb

theorem repeated (hb : 0 ≤ D₀) (d : Direct.List)
    (h : ¬ ∀ᶠ i in atTop, Screens W φ (method hb d i m) L B T) :
    ∃ (g : ℝ → Probes) (r : ℕ → ℕ), StrictMono r ∧ MovingProbes (route m g) ∧
      (route m g).Profiles ∧ ∀ i, ∃ J rates,
        Returns W φ (route m g) L B J T rates (bank hb d (r i)).tests := by
  obtain ⟨r,hr,hf⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  let f (i : ℕ) := (bank hb d (r i)).tests
  have he (i : ℕ) : ∃ J rates, ∀ A : ℝ, ∃ v : Visit (law P : Measure (Space Ω))
      (CourseRange W φ (route m (f i)) L B),
      A ≤ v.p.i.length ∧ Broken W φ (route m (f i)) L B J T rates v := by
    have hu := hf i
    unfold Screens at hu
    obtain ⟨J,hu⟩ := not_forall.mp hu
    obtain ⟨rates,hu⟩ := not_forall.mp hu
    obtain ⟨_,hu⟩ := not_forall.mp hu
    obtain ⟨_,hu⟩ := _root_.not_imp.mp hu
    refine ⟨J,rates,?_⟩
    intro A
    obtain ⟨N,hn,hN⟩ := frequently_atTop.mp (not_eventually.mp hu) A
    push_neg at hN
    obtain ⟨v,hv,ho,hN⟩ := hN
    exact ⟨v,hn.trans hv,ho,hN⟩
  choose J rates hv using he
  let tests (g : ℝ → Probes) i (n : ℕ) := ∃ v : Visit (law P : Measure (Space Ω))
      (CourseRange W φ (route m g) L B),
      n ≤ v.p.i.length ∧ Broken W φ (route m g) L B (J i) T (rates i) v ∧
        ∀ z, (v.site.window z).probes = f i (Real.sqrt v.time)
  have hc (i n : ℕ) (b : ℝ) (hp : 0 < b) : ∃ a : ℝ, 0 < a ∧
      ∀ g, EqOn (f i) g (Icc a b) → tests g i n := by
    have hh := Real.tendsto_exp_atBot.comp
      ((tendsto_id : Tendsto (fun n : ℝ => n) atTop atTop).const_mul_atTop_of_neg
        (neg_lt_zero.mpr (half_pos q.setup.beta)))
    obtain ⟨R,hR⟩ := eventually_atTop.mp (hh.eventually (ge_mem_nhds hp))
    obtain ⟨v,hv,he⟩ := hv i (max (n:ℝ) R)
    obtain ⟨a,ha,hs⟩ := shrink (v := v) b (hR _ (le_of_max_le_right hv))
    refine ⟨a,ha,?_⟩
    intro g hg
    obtain ⟨w,hw,hℓ,hp⟩ := migrate (v := v) (g := g) (fun j hj => hg (hs j hj)) he
    exact ⟨w,(le_of_max_le_left hv).trans_eq hℓ.symm,hw,hp⟩
  obtain ⟨g,hm,hl,hh⟩ := interlace m f tests hc (fun i => (family hb d (r i) m).moving)
    (fun i => common hb d (r i) m)
  exact ⟨g,r,hr,hm,hl,fun i => ⟨J i,rates i,hh i⟩⟩

end Critical.Shield.Alarm.Selection

