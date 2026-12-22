import PaperAlignment.PrefixMarkReading

/-! The marked mean can be observed before the next test. Only a cap
up to the observation is used to integrate its drift. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance prefixMarkSegmentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
variable {x : ℝ}

open Alarm.Mass Set OffBall.Source.Scan
variable {a : Course (Space Ω) m} {i j : ℕ} {t : ℝ}


theorem partial_mark_change {scope : Course (Space Ω) m → Prop}
    {b : Visit (law P : Measure (Space Ω)) scope} (r : Scan.Track b)
    (h : b.p.Origin W φ L B) (hj : j ≤ r.k)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    {A : ℝ} (ha : 0 ≤ A)
    (bound : ∀ x ∈ Icc (r.logRadius j) t, |Mark.driftJ r j x| ≤ A) :
    |Mark.meanJ r j t - Mark.meanJ r j (r.logRadius j)| ≤ A := by
  rcases ht.1.eq_or_lt with he|hl
  · rw [he,sub_self,abs_zero]
    exact ha
  obtain ⟨hc,hd⟩ := Mark.meanJ_deriv r h hj
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (Mark.meanJ r j) (Mark.driftJ r j) hl
    (hc.mono (Icc_subset_Icc_right ht.2)) (fun x hx => hd x ⟨hx.1,hx.2.trans_le ht.2⟩)
  have hu := bound x (Ioo_subset_Icc_self hx)
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hl),div_le_iff₀ (sub_pos.mpr hl)] at hu
  exact hu.trans (mul_le_of_le_one_right ha ((sub_le_sub_right ht.2 _).trans (Scan.duration r hj)))

theorem PeelControl.uniform_mark_segment (h : PeelControl W φ q m L B J rates e)
    (hm : m.Profiles) :
    ∀ ε > (0:ℝ), ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ j < a.r.k, priorSafe a P j →
      ∀ t ∈ a.r.arc j,
      nearCap a P (rates.height φ β J*a.i.variance) (coupling a.i.strength a.i.ε) j t →
        |prefixJ P a j t - prefixJ P a j (a.r.logPoint j)| < ε := by
  intro ε hε
  obtain ⟨e',hp⟩ := h.prefix
  obtain ⟨K,C,N₀,hK,hC,hc⟩ := Mark.slow (L:=L+1) (B:=B) W φ m hm
    (lt_min e'.top zero_lt_one) (min_le_right _ _) e'.rate e'.strength
  have hh := Mark.billJ_small.const_mul C
  rw [mul_zero] at hh
  filter_upwards [hp K hK,eventually_ge_atTop N₀,hh.eventually (gt_mem_nhds hε)]
    with N hn hn₀ he a ha hr j hj hs t ht hf
  subst N
  let b : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B) :=
    ⟨a,hr.origin,j,hj,(a.r.tiles j).label 0,fun i hi => (hs i hi).safe⟩
  have hh := full_arc (b:=b) (j:=j) le_rfl ht
  have h₀ : a.r.logPoint j = (full b).logRadius j := by rw [Mesh.logPoint,min_eq_left hj.le]; rfl
  rw [h₀]
  apply lt_of_le_of_lt _ he
  refine partial_mark_change (full b) hr.origin (j:=j) le_rfl hh
    (mul_nonneg hC (Mark.billJ_nonneg hr.origin.regular.large.le)) ?_
  intro x hx
  have hx' := Icc_subset_Icc_right hh.2 hx
  have hcx := scan_arc (b:=b) (j:=j) le_rfl hx'
  have hu := (hn a rfl hr j hj.le x hcx (hf.restrict_earlier le_rfl hcx hx.2) hs).2
  rw [NearPoints,track_field (full b) hr.origin (j:=j) le_rfl hx'] at hu
  exact hc hr.origin hn₀ (full b) j le_rfl x hx' (fun z hz => hu z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩)

end Critical.Shield.Method
