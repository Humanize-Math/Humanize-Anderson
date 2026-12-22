import Critical.SpatialNestPair
import Critical.JointReadSet

/-! A localized event records its last noise coordinate. Finite
intersections and unions use the longest tape, retaining the same
bound on the input radius. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}

def Reads (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (a : Course (Space Ω) m)
    (x : UnitTorus) (s : ℝ) (E : Set (Space Ω)) : Prop :=
  E = ∅ ∨ ∃ l < a.r.k, Real.sqrt (a.r.t (l+1)) ≤ s ∧ m.padding φ a.i a.r l ≤ s ∧
    m.localized Wn φ a.i a.r l (testing s x) E

theorem read_resize (he : m.localized Wn φ a.i a.r i (testing s x) E)
    (hi : i ≤ j) (hs : s ≤ t) :
    m.localized Wn φ a.i a.r j (testing t x) E := by
  obtain ⟨U,hu,rfl,h⟩ := he
  let view (u : Tape j) : Tape i := fun z => u (Fin.castLE (Nat.add_le_add_right hi 2) z)
  have hm : Measurable view := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  refine ⟨view ⁻¹' U,hu.preimage hm,rfl,fun u v huv => h _ _ ?_⟩
  intro l z hz
  exact huv _ z ((Metric.closedBall_subset_closedBall hs) hz)

theorem Reads.mono (he : Reads Wn φ a x s E) (hs : s ≤ t) : Reads Wn φ a x t E := by
  rcases he with h|⟨l,hl,hr,hp,hh⟩
  · exact .inl h
  exact .inr ⟨l,hl,hr.trans hs,hp.trans hs,read_resize (a := a) hh le_rfl hs⟩

private theorem combine (he : m.localized Wn φ a.i a.r i (testing s x) E)
    (hf : m.localized Wn φ a.i a.r i (testing s x) F) :
    m.localized Wn φ a.i a.r i (testing s x) (E ∪ F) ∧
    m.localized Wn φ a.i a.r i (testing s x) (E ∩ F) := by
  obtain ⟨U,hu,rfl,h⟩ := he
  obtain ⟨V,hv,rfl,g⟩ := hf
  exact ⟨⟨U ∪ V,hu.union hv,rfl,fun u v huv hh => hh.imp (h u v huv) (g u v huv)⟩,
    ⟨U ∩ V,hu.inter hv,rfl,fun u v huv hh => ⟨h u v huv hh.1,g u v huv hh.2⟩⟩⟩

theorem Reads.both (he : Reads Wn φ a x s E) (hf : Reads Wn φ a x s F) :
    Reads Wn φ a x s (E ∪ F) ∧ Reads Wn φ a x s (E ∩ F) := by
  rcases he with rfl|⟨k,hk,hr,hp,hh⟩
  · exact ⟨by simpa using hf,.inl (empty_inter _)⟩
  rcases hf with rfl|⟨l,hl,hr',hp',hh'⟩
  · exact ⟨by rw [union_empty]; exact .inr ⟨k,hk,hr,hp,hh⟩,.inl (inter_empty _)⟩
  rcases le_total k l with h|h
  · obtain ⟨h₁,h₂⟩ := combine (a := a) (read_resize (a := a) hh h le_rfl) hh'
    exact ⟨.inr ⟨l,hl,hr',hp',h₁⟩,.inr ⟨l,hl,hr',hp',h₂⟩⟩
  obtain ⟨h₁,h₂⟩ := combine (a := a) hh (read_resize (a := a) hh' h le_rfl)
  exact ⟨.inr ⟨k,hk,hr,hp,h₁⟩,.inr ⟨k,hk,hr,hp,h₂⟩⟩

theorem reads_union {I : Type} (f : I → Set (Space Ω)) (A : Finset I)
    (he : ∀ i ∈ A, Reads Wn φ a x s (f i)) :
    Reads Wn φ a x s (⋃ i ∈ A, f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact .inl (by simp)
  | @insert i A hi ih =>
    rw [Finset.set_biUnion_insert]
    exact ((he i (Finset.mem_insert_self _ _)).both
      (ih (fun l hl => he _ (Finset.mem_insert_of_mem hl)))).1

theorem reads_inter {f : ℕ → Set (Space Ω)} {A : Finset ℕ} (ha : A.Nonempty)
    (he : ∀ i ∈ A, Reads Wn φ a x s (f i)) :
    Reads Wn φ a x s (Cloud.simultaneous f A) := by
  induction A using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty ha).elim
  | @insert i A hi ih =>
    have hh := he i (Finset.mem_insert_self _ _)
    rcases A.eq_empty_or_nonempty with rfl|h
    · simpa [Cloud.simultaneous] using hh
    rw [Cloud.simultaneous,Finset.set_biInter_insert]
    exact (hh.both (ih h (fun l hl => he _ (Finset.mem_insert_of_mem hl)))).2

end Critical.Shield.Spatial
