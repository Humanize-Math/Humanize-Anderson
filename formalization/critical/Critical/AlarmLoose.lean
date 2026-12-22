import Critical.AlarmRealVector
import Critical.AlarmRepair

/-! The induction event is relaxed by two probe units and by one
Rayleigh unit. The finite-range upper trigger therefore has the same
price as the one used in the induction. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {scope : Course Z m → Prop}
    {v : Visit μ scope} {b : ℕ → Visit μ scope} {M J : ℝ}

namespace Site
variable (v : Site Z m)

def relaxed : Set Z :=
  let t := v.r.t (v.j+1)
  let w := Real.sqrt t
  {ω | ∃ y, dist y v.z ≤ 2*w ∧
    (m.H-2 ≤ (m.probes w).run v.b v.a t (m.C*⌊v.i.length⌋₊*w) ω y ∨
      Screen.rayleigh v.a (Screen.form (v.b.A ω)) t (testing (m.width.B*w) y) ≤ 7*(10*s.δ))}

theorem included : v.event ⊆ v.relaxed := by
  rintro ω ⟨y,hy,hi|hi⟩
  · exact ⟨y,hy,Or.inl ((sub_le_self _ (by norm_num)).trans hi.le)⟩
  · exact ⟨y,hy,Or.inr (hi.le.trans (by linarith only [s.pos]))⟩

theorem see (ω : Z) (hc : Reflects (Local.op v.a (v.b.A ω) (v.r.t (v.j+1))))
    (h : ω ∈ v.relaxed) :
    Nonempty (High (v.window ω) (m.H-3)) ∨
      ∃ p : Ray (v.window ω) (4/3*(10*s.δ)), unitTorusL2Conjugation p.low.u = p.low.u := by
  obtain ⟨y,hy,hi|hi⟩ := h
  · obtain ⟨i,h⟩ := (m.probes _).detect _ _ _ _ (m.H-3)
      (lt_of_lt_of_le (show m.H-3 < m.H-2 by linarith only) hi)
    exact Or.inl ⟨⟨y,hy,i,h⟩⟩
  · obtain ⟨p,hp⟩ := real_low (mul_pos (lt_of_lt_of_le (by norm_num) m.width.wide)
      (Real.sqrt_pos.mpr (v.r.pos _))) (mul_pos (by norm_num) s.pos) hc hi
    exact Or.inr ⟨⟨y,hy,p⟩,hp⟩

end Site

def Course.trusted (p : Course Z m) (μ : Measure Z) (j : ℕ) :=
  ∀ u, μ.real (p.site j u).relaxed ≤ deviation p.i p.x p.τ (p.r.t (j+1))

theorem Course.trusted.safe [IsFiniteMeasure μ] {p : Course Z m} {j : ℕ}
    (h : p.trusted μ j) : p.safe μ j :=
  fun i => (measureReal_mono (p.site j i).included).trans (h i)

def Visit.Trusted (v : Visit μ scope) := ∀ j < v.j, v.p.trusted μ j

theorem Visit.Trusted.price [IsFiniteMeasure μ] (h : v.Trusted) (ha : Regular v.p)
    (j : ℕ) (hj : j < v.j) (u : Fin (v.p.r.tiles j).n) :
    μ (v.p.site j u).relaxed ≤ ENNReal.ofReal (Real.exp (-(β/2)*v.p.i.length)) := by
  rw [← ofReal_measureReal (μ := μ) (s := (v.p.site j u).relaxed) (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  refine (h j hj u).trans ?_
  change Seed.deviation (v.p.site j u).i (v.p.site j u).x (v.p.site j u).τ
    ((v.p.site j u).r.t ((v.p.site j u).j + 1)) ≤ _
  rw [← (v.p.site j u).price]
  have hl : β/3 ≤ (v.p.site j u).margin := (ha.margin _ (hj.trans v.inside)).1
  have ht : -(rate (v.p.site j u).margin) ≤ -(β/2) := by
    unfold rate
    linarith only [hl,s.beta]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht v.p.i.length_pos.le)

structure ProbeEquation (h : EuclideanRealL2) {b : ℕ → Window} {H : ℝ}
    (p : ∀ n, High (b n) H) (δ : ℝ) where
  stage : ∀ n, Stage (b n).a (b n).A (b n).t δ
  f : EuclideanRealL2
  u : EuclideanRealL2
  unit : ‖f‖ ≤ 1
  equation : Solution h u f zero_lt_one
  limit : Tendsto (fun n =>
    let g := (b n).probes.p (p n).i (p n).y
    (⟪g,(stage n).R g⟫_ℂ).re/(b n).t) atTop (𝓝 ⟪f,u⟫_ℝ)

theorem ProbeEquation.exclude {h : EuclideanRealL2} {b : ℕ → Window} {H δ : ℝ}
    {p : ∀ n, High (b n) H} (q : ProbeEquation h p δ)
    (ht : TalentiSharpSobolev4) (hx : ‖h‖ ≤ (99/100)*Real.sqrt sobolevSq)
    (hd : 0 < δ) (hH : 100 < H) : False := by
  have hi : H ≤ ⟪q.f,q.u⟫_ℝ := ge_of_tendsto q.limit (.of_forall fun n =>
    (p n).high.le.trans ((q.stage n).compression hd _ _))
  have hm := hi.trans (q.equation.probe ht hx)
  nlinarith only [hm,hH,q.unit,norm_nonneg q.f]

structure Equations (v : ℕ → Visit μ scope) (f : ℕ → EuclideanRealL2)
    (X : ℕ → Z → ℕ → ℝ) (bad : ℕ → ℕ → Set Z) (J : ℝ) : Prop where
  probes : ∀ ρ ω h, Along f X bad ρ ω h →
    ∀ p : ∀ n, High (observe (observations v) ρ ω n) (m.H-3),
    ∃ η : ℕ → ℕ, StrictMono η ∧ Nonempty (ProbeEquation (H := m.H-3)
      (b := observe (observations v) ρ ω ∘ η) h (fun n => p (η n)) (10*s.δ))
  tests : ∀ ρ ω h, Along f X bad ρ ω h →
    ∀ p : ∀ n, Ray (observe (observations v) ρ ω n) (4/3*(10*s.δ)),
    (∀ n, unitTorusL2Conjugation (p n).low.u = (p n).low.u) →
    ∃ η : ℕ → ℕ, StrictMono η ∧ Nonempty (Repair (δ := 10*s.δ)
      (b := observe (observations v) ρ ω ∘ η) h (fun n => p (η n)) J)

private theorem separate_choices {P Q : ℕ → Prop} (h : ∀ n, P n ∨ Q n) :
    (∃ η : ℕ → ℕ, StrictMono η ∧ ∀ n, P (η n)) ∨
    (∃ η : ℕ → ℕ, StrictMono η ∧ ∀ n, Q (η n)) := by
  by_cases hp : ∃ᶠ n in atTop, P n
  · exact Or.inl (extraction_of_frequently_atTop hp)
  · have hq : ∀ᶠ n in atTop, Q n := (not_frequently.mp hp).mono fun n hn => (h n).resolve_left hn
    exact Or.inr (extraction_of_frequently_atTop hq.frequently)


def Priced (b : ℕ → Visit μ scope) :=
  ∀ᶠ n in atTop, μ.real (b n).site.relaxed ≤
    Seed.deviation (b n).p.i (b n).p.x (b n).p.τ (b n).time

theorem Equations.estimate [IsProbabilityMeasure μ] (d : Statistics (fun _ => μ) (observations b) M)
    (h : Equations b d.f d.X d.bad J)
    (hc : ∀ n z, Reflects (Local.op (b n).p.a (((b n).p.pre (b n).j).A z) (b n).time))
    (ht : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J)
    (hJ : 8*(10*s.δ)*J < 1/100) : Priced b := by
  have hd : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  refine Filter.Eventually.mono (Projections.estimate d (fun n => (b n).site.relaxed) ?_)
    (fun n hn => hn.trans_eq (b n).site.price)
  intro ρ ω f hf he
  rcases separate_choices (fun n => (b (ρ n)).site.see (ω n) (hc _ _) (he n)) with
    ⟨t,htt,hh⟩|⟨t,htt,hh⟩
  · have hs := hf.sub htt
    obtain ⟨_,_,⟨q⟩⟩ := h.probes (ρ ∘ t) (ω ∘ t) f ⟨hs.mono,hs.size,hs.limit,hs.avoid⟩
      (fun n => Classical.choice (hh n))
    exact q.exclude ht hf.size hd (by linarith only [hH])
  · choose p hp using hh
    have hs := hf.sub htt
    obtain ⟨_,_,⟨q⟩⟩ := h.tests (ρ ∘ t) (ω ∘ t) f ⟨hs.mono,hs.size,hs.limit,hs.avoid⟩ p hp
    exact q.exclude ht hf.size hd hj hJ

def Induction (μ : Measure Z) (scope : Course Z m → Prop) :=
  ∀ v : ℕ → Visit μ scope, Tendsto (length v) atTop atTop → (∀ n, (v n).Trusted) →
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Priced (v ∘ ρ)

theorem Induction.uniform [IsProbabilityMeasure μ] (h : Induction μ scope) :
    ∃ T : ℝ, ∀ p : Course Z m, scope p → T ≤ p.i.length → ∀ j < p.r.k, p.trusted μ j := by
  have ha : ∃ T : ℝ, ∀ v : Visit μ scope, v.Trusted → T ≤ v.p.i.length →
      μ.real v.site.relaxed ≤ deviation v.p.i v.p.x v.p.τ (v.p.r.t (v.j+1)) := by
    by_contra! hfail
    choose v hv ht he using fun n : ℕ => hfail n
    have hl := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
    obtain ⟨ρ,_,hd⟩ := h v hl hv
    obtain ⟨n,hn⟩ := hd.exists
    exact not_le_of_gt (he (ρ n)) hn
  obtain ⟨T,ht⟩ := ha
  refine ⟨T,?_⟩
  intro p hp hL j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj u
    exact ht ⟨p,hp,j,hj,u,fun i hi => (ih i hi (hi.trans hj)).safe⟩
      (fun i hi => ih i hi (hi.trans hj)) hL

end Critical.Shield.Alarm

