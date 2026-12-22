import Critical.AlarmSelect
import Critical.AlarmLimit

/-! The activation estimate on a moving sequence of pre-change sites.
The probabilistic inputs concern scalar projections and the localization
errors. Compactness is needed only on a sequence whose profile has
already been selected, never on a conditional activation law. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {Z : Type} [MeasurableSpace Z] {β : ℝ} {s : Setup β} {m : Method s}

structure Site (Z : Type) [MeasurableSpace Z] {β : ℝ} {s : Setup β} (m : Method s) where
  i : Cutoff
  x : ℝ
  N : ℝ
  τ : ℝ
  r : Mesh s N τ
  a : RealAxis.HeatSymbol
  j : ℕ
  b : Sample Z
  z : UnitTorus

namespace Site
variable (v : Site Z m)

def margin := 1+v.x-elapsed v.i v.τ (v.r.t (v.j+1))
def event := {ω | m.alarm v.r v.a ⌊v.i.length⌋₊ v.j v.b v.z ω}

def window (ω : Z) : Window :=
  let w := Real.sqrt (v.r.t (v.j+1))
  ⟨v.a,v.b.A ω,v.r.t (v.j+1),v.r.pos _,v.z,m.probes w,m.C*⌊v.i.length⌋₊*w,m.width.B*w⟩

theorem detect (ω : Z) (h : ω ∈ v.event) :
    Nonempty (High (v.window ω) m.H) ∨ Nonempty (Ray (v.window ω) (10*s.δ)) := by
  obtain ⟨y,hy,⟨i,hi⟩|⟨f⟩⟩ := witness (show m.alarm v.r v.a ⌊v.i.length⌋₊ v.j v.b v.z ω from h)
  · exact Or.inl ⟨⟨y,hy,i,hi⟩⟩
  · exact Or.inr ⟨⟨y,hy,Classical.choice f⟩⟩

theorem price : Real.exp (-(rate v.margin)*v.i.length) =
    deviation v.i v.x v.τ (v.r.t (v.j+1)) := by
  unfold deviation rate margin
  congr 1
  ring

end Site

variable {μ : ℕ → Measure Z} {v : ℕ → Site Z m} {M J : ℝ}

abbrev Statistics (μ : ℕ → Measure Z) (v : ℕ → Site Z m) (M : ℝ) :=
  Projections μ (fun n => (v n).i.length) (fun n => (v n).margin) M

def observe (v : ℕ → Site Z m) (ρ : ℕ → ℕ) (ω : ℕ → Z) (n : ℕ) :=
  (v (ρ n)).window (ω n)

structure Compactness (d : Statistics μ v M) (J : ℝ) : Prop where
  probes : ∀ ρ ω h, Selected d ρ ω h → ∀ p : ∀ n, High (observe v ρ ω n) m.H,
    ∃ η : ℕ → ℕ, StrictMono η ∧
      Nonempty (ProbeLimit (H := m.H) (b := observe v ρ ω ∘ η) h (fun n => p (η n)) (10*s.δ))
  tests : ∀ ρ ω h, Selected d ρ ω h → ∀ p : ∀ n, Ray (observe v ρ ω n) (10*s.δ),
    ∃ η : ℕ → ℕ, StrictMono η ∧
      Nonempty (Passage (δ := 10*s.δ) (b := observe v ρ ω ∘ η) h (fun n => p (η n)) J)

private theorem homogeneous {P Q : ℕ → Prop} (h : ∀ n, P n ∨ Q n) :
    (∃ η : ℕ → ℕ, StrictMono η ∧ ∀ n, P (η n)) ∨
    (∃ η : ℕ → ℕ, StrictMono η ∧ ∀ n, Q (η n)) := by
  by_cases hp : ∃ᶠ n in atTop, P n
  · exact Or.inl (extraction_of_frequently_atTop hp)
  · have hq : ∀ᶠ n in atTop, Q n := (not_frequently.mp hp).mono fun n hn => (h n).resolve_left hn
    exact Or.inr (extraction_of_frequently_atTop hq.frequently)

theorem Compactness.estimate [∀ n, IsProbabilityMeasure (μ n)]
    {d : Statistics μ v M} (h : Compactness d J)
    (hH : 100 < m.H) (hJ : 6*(10*s.δ)*J < 1/100) :
    ∀ᶠ n in atTop, (μ n).real (v n).event ≤
      deviation (v n).i (v n).x (v n).τ ((v n).r.t ((v n).j+1)) := by
  have hd : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  refine Filter.Eventually.mono (Projections.estimate d (fun n => (v n).event) ?_)
    (fun n hn => hn.trans_eq (v n).price)
  intro ρ ω f hf he
  rcases homogeneous (fun n => (v (ρ n)).detect (ω n) (he n)) with
    ⟨t,ht,hh⟩|⟨t,ht,hh⟩
  · obtain ⟨_,_,⟨q⟩⟩ := h.probes _ _ _ (hf.sub ht) (fun n => Classical.choice (hh n))
    exact q.exclude hf.size hd hH
  · obtain ⟨_,_,⟨q⟩⟩ := h.tests _ _ _ (hf.sub ht) (fun n => Classical.choice (hh n))
    exact q.exclude hf.size hd hJ

end Critical.Shield.Alarm

