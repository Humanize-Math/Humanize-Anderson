import PaperAlignment.FormSpatial

/-! No prior probability certificates are supplied with an input
record. The cap produces these on a subsequence and the conditional
locality assumption refers directly to the physical inputs. -/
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
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p σ : ℝ} {hσ : 0 < σ}

structure Frame (Ω : Type) [MeasurableSpace Ω] (m : Method q.setup) where
  a : Course (Space Ω) m
  j : ℕ
  inside : j < a.r.k
  u : Fin (a.r.tiles j).n

namespace Frame
variable (f : Frame Ω m)

def radius := Real.sqrt (f.a.r.t (f.j+1))
def center := (f.a.r.tiles f.j).center f.u

def admitted (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B J : ℝ) (rates : Contact.Rates) : Prop :=
  AdmissibleRecord W φ q m L B J f.a ∧
  withinCap f.a P (rates.height φ β J * f.a.i.variance) (f.j+1)

def localEvent (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (A : Set (Space Ω)) (κ : ℝ) : Prop :=
  ∃ l < f.j, ∃ (y : UnitTorus) (R : ℝ), 0 < R ∧
    R + m.padding φ f.a.i f.a.r l ≤ κ*f.radius ∧
    m.localized W φ f.a.i f.a.r l (testing R y) A

def visit (ha : f.a.Origin W φ (L+1) B) (h : priorSafe f.a P (f.j+1)) :
    Visit (supply P) (CourseRange W φ m L B) :=
  ⟨f.a,ha,f.j,f.inside,f.u,fun i hi => (h i (Nat.lt_succ_of_lt hi)).safe⟩

end Frame

def AtPrice (P : ProbabilityMeasure Ω) (f : ℕ → Frame Ω m) (p : ℝ)
    (E : ℕ → Set (Space Ω)) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, Real.exp (-((p+e n)*(f n).a.i.length)) ≤ (supply P).real (E n)

def Realization (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B H : ℝ) (f : ℕ → Frame Ω m)
    (p : ℝ) (E : ℕ → Set (Space Ω)) (hσ : 0 < σ) (zero : Bool) : Prop :=
  ∃ (ρ : ℕ → ℕ) (v : ℕ → Visit (supply P) (CourseRange W φ m L B)),
    StrictMono ρ ∧ (∀ n, (v n).p = (f (ρ n)).a ∧ (v n).j = (f (ρ n)).j ∧
      (v n).site.z = (f (ρ n)).center) ∧
    ∃ b : PaperChoice W φ v H p (E ∘ ρ), (zero = true → b.profile = 0) ∧ Nonempty (b.Spatial hσ)

def FrameSelection (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B H : ℝ)
    (rates : Contact.Rates) (hσ : 0 < σ) : Prop :=
  ∀ (J : ℝ) (f : ℕ → Frame Ω m), Tendsto (fun n => (f n).a.i.length) atTop atTop →
    (∀ᶠ n in atTop, (f n).admitted W φ L B J rates) →
    Tendsto (fun n => (f n).a.i.ε/(f n).radius) atTop (𝓝 0) →
    ∀ p : ℝ, 0 ≤ p → p < H → ∀ E, AtPrice P f p E →
      Realization W φ L B H f p E hσ false ∧
      ∀ (A : ℕ → Set (Space Ω)) (κ γ : ℕ → ℝ),
        Tendsto κ atTop (𝓝 0) → Tendsto γ atTop (𝓝 0) →
        (∀ᶠ n in atTop, (f n).localEvent W φ (A n) (κ n) ∧ E n ⊆ A n ∧
          Real.exp (-γ n*(f n).a.i.length)*(supply P).real (A n) ≤ (supply P).real (E n)) →
        Realization W φ L B H f p E hσ true

theorem PaperPrefixAt.frames (hp : PaperPrefixAt W φ m L B T rates)
    (hs : SpatialSelectionAt W φ m L B H rates hσ) : FrameSelection W φ m L B H rates hσ := by
  intro J f hl ha ht p h₀ hH E hE
  obtain ⟨_,_,h⟩ := hp (show (0:ℝ) < 1/16 by norm_num) le_rfl J 1 le_rfl
  have hw : ∀ᶠ n in atTop, (f n).admitted W φ L B J rates ∧
      priorSafe (f n).a P ((f n).j+1) := by
    filter_upwards [ha,hl.eventually h] with n hn hm
    exact ⟨hn,((hm (f n).a rfl hn.1 ((f n).j+1) (f n).inside).1 hn.2).1⟩
  obtain ⟨ρ,hr,hu⟩ := extraction_of_frequently_atTop hw.frequently
  let v (n : ℕ) := (f (ρ n)).visit (hu n).1.1.origin (hu n).2
  have hprice : AtCost v p (E ∘ ρ) := by
    obtain ⟨e,he,hb⟩ := hE
    intro a ha'
    suffices hx : ∀ᶠ n in atTop, Real.exp (-a*(f n).a.i.length) ≤ (supply P).real (E n) from
      hr.tendsto_atTop.eventually hx
    filter_upwards [hb,he.eventually (gt_mem_nhds (sub_pos.mpr ha'))] with n hn he'
    refine le_trans (Real.exp_le_exp.mpr ?_) hn
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [he']) (f n).a.i.length_pos.le)
  obtain ⟨⟨b,hb⟩,hc⟩ := hs J v (hl.comp hr.tendsto_atTop) (.of_forall fun n => (hu n).1)
    (ht.comp hr.tendsto_atTop) p h₀ hH (E ∘ ρ) hprice
  refine ⟨⟨ρ,v,hr,fun _ => ⟨rfl,rfl,rfl⟩,b,by simp,hb⟩,?_⟩
  intro A κ γ hk hg hx
  obtain ⟨c,hc₀,hh⟩ := hc (A ∘ ρ) (κ ∘ ρ) (γ ∘ ρ)
    (hk.comp hr.tendsto_atTop) (hg.comp hr.tendsto_atTop) (hr.tendsto_atTop.eventually hx)
  exact ⟨ρ,v,hr,fun _ => ⟨rfl,rfl,rfl⟩,c,fun _ => hc₀,hh⟩

theorem frame_selection (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (H T : ℝ) (hH : 0 ≤ H)
    (hL : 0 ≤ L+1) (hβ : β ≤ 1/100000000)
    (hδ : q.δ ≤ β) (hh : 103 < m.H) (hh' : m.H ≤ 104) :
    ∀ᶠ B in atTop, ∃ (a : Method q.setup) (b : Bank) (rates : Contact.Rates), a.H = m.H ∧ a.width.B = m.width.B ∧
      a.C = m.C ∧ a.probes = b.tests ∧ Nonempty (Family a) ∧
      PaperPrefixAt W φ a L B T rates ∧
      ∀ {σ : ℝ} (hσ : 0 < σ), σ ≤ 1/16 → FrameSelection W φ a L B H rates hσ := by
  filter_upwards [spatial_selection W φ m H T hH hL hβ hδ hh hh'] with B hB
  obtain ⟨a,b,rates,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hB
  exact ⟨a,b,rates,h₁,h₂,h₃,h₄,h₅,h₆,fun {_} hθ hθ' => h₆.frames (h₇ hθ hθ')⟩

end Critical.Shield.Alarm.Selection

#print axioms Critical.Shield.Alarm.Selection.frame_selection