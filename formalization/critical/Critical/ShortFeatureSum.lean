import Critical.ShortFeaturePair

/-! Uniform integrability of the six assignments at a fixed cutoff. -/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

namespace Slot
variable {X : Type*} [MeasurableSpace X] {f g : X → ℝ}

theorem plus (h : Slot f) (k : Slot g) : Slot (fun x => f x + g x) := by
  obtain ⟨A,ha⟩ := h.bound
  obtain ⟨B,hb⟩ := k.bound
  exact ⟨h.meas.add k.meas,A+B,fun x => (abs_add_le _ _).trans (add_le_add (ha x) (hb x))⟩

theorem times (h : Slot f) (k : Slot g) : Slot (fun x => f x * g x) :=
  ⟨h.meas.mul k.meas,by
    obtain ⟨C,hc⟩ := (h.prod k).bound
    exact ⟨C,fun x => hc (x,x)⟩⟩

theorem finite {m : Measure X} [IsFiniteMeasure m] (h : Slot f) : Integrable f m := by
  obtain ⟨C,hc⟩ := h.bound
  exact (integrable_const C).mono' h.meas.aestronglyMeasurable (.of_forall hc)

end Slot

namespace HeatVectors

variable {X : Type*} [MeasurableSpace X] {w : ℝ} (hw : 0 < w)
include hw

theorem end_slot {u v : X → UnitTorus} (hu : Measurable u) (hv : Measurable v) :
    Slot (fun x => endWeight w (u x) (v x)) := by
  obtain ⟨B,hb⟩ := isCompact_univ.exists_bound_of_continuousOn
    (endWeight_continuous hw).continuousOn
  exact ⟨endWeight_meas hu hv w,B,fun x => hb (u x,v x) (Set.mem_univ _)⟩

theorem pair_slot {u v : X → Ends} (hu : Measurable u) (hv : Measurable v) :
    Slot (fun x => pairWeight w (u x) (v x)) :=
  (end_slot hw hu.fst hv.fst).times (end_slot hw hu.snd hv.snd)

theorem assignment_slot {a b c : X → Ends} {p : X → Triple Ends}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hp : Measurable p) :
    Slot (fun x => assignment w (a x) (b x) (c x) (p x)) :=
  ((pair_slot hw ha hp.fst.fst).times (pair_slot hw hb hp.fst.snd)).times (pair_slot hw hc hp.snd)

def sixWeight (w : ℝ) (s : Ends) (p : Triple Ends) :=
  let t := (s.1,s.1)
  let u := (s.2,s.2)
  assignment w s t u p + assignment w s u t p + assignment w t s u p +
    assignment w u s t p + assignment w t u s p + assignment w u t s p

theorem six_slot : Slot (Function.uncurry (sixWeight w)) := by
  let s := @Prod.fst Ends (Triple Ends)
  let t (p : Ends × Triple Ends) := (p.1.1,p.1.1)
  let u (p : Ends × Triple Ends) := (p.1.2,p.1.2)
  have hs : Measurable s := measurable_fst
  have ht : Measurable t := measurable_fst.fst.prodMk measurable_fst.fst
  have hu : Measurable u := measurable_fst.snd.prodMk measurable_fst.snd
  have h {a b c : Ends × Triple Ends → Ends} (ha : Measurable a) (hb : Measurable b)
      (hc : Measurable c) : Slot (fun p => assignment w (a p) (b p) (c p) p.2) :=
    assignment_slot hw ha hb hc measurable_snd
  exact (((((h hs ht hu).plus (h hs hu ht)).plus (h ht hs hu)).plus (h hu hs ht)).plus
    (h ht hu hs)).plus (h hu ht hs)

end HeatVectors
end Critical.ShortTest
