import Critical.CapFirst
import Critical.CapTube
import Critical.CapRadial

/-!
Sections 7 and 12. Continuity of radial shooting on the mass
interval. The domain of the measured field may vary with the mass.
We use continuity on precisely the reached set, even at early exits
and separated copies of a scheduled change.
-/
noncomputable section
namespace Critical.Cap
open Set Topology Filter
set_option maxHeartbeats 420000

structure Sweep {X : Type*} [TopologicalSpace X] (B : ℝ) (F : X → ℝ) (D : Set X) where
  I : Set ℝ
  compact : IsCompact I
  first : ℝ
  last : ℝ
  start : IsLeast I first
  finish : IsGreatest I last
  time : ℝ → ℝ
  stop : X → ℝ
  stops : ∀ z ∈ D, stop z ∈ I
  q : X → ℝ
  positive : ∀ z ∈ D, 0 < q z
  variance : ContinuousOn q D
  a : X × ℝ → ℝ
  visible : ContinuousOn a (reached D I stop)
  exit : ∀ z ∈ D, stop z < last → 4*B*q z ≤ |a (z,stop z)|
  output : ∀ z ∈ D, F z = clip B (a (z,stop z)/q z)
  radial : ∀ z ∈ D, ∀ s ∈ I, s ≤ stop z →
    Nonempty (Radial B (q z) (a (z,s)) (a (z,stop z))
      (Real.exp (2*(time (stop z)-time s))))

namespace Sweep
variable {X : Type*} [TopologicalSpace X] {B : ℝ} {D : Set X} {F : X → ℝ} (p : Sweep B F D)

def m (r : X × ℝ) := p.a r / p.q r.1

theorem continuous : ContinuousOn p.m (reached D p.I p.stop) :=
  p.visible.div (p.variance.comp continuous_fst.continuousOn (fun _ h => h.1))
    (fun _ hr => (p.positive _ hr.1).ne')

theorem exit_value {x : X} (hx : x ∈ D) (hs : p.stop x < p.last) :
    4*B ≤ |p.m (x,p.stop x)| := by
  have hp := p.positive x hx
  change 4*B ≤ |p.a (x,p.stop x)/p.q x|
  rw [abs_div,abs_of_pos hp,le_div_iff₀ hp]
  exact p.exit x hx hs

include p in
theorem local_prefixes (hB : 0 < B) :
    ∀ x ∈ D, ∃ t : X → ℝ, ContinuousWithinAt t D x ∧
      ((∀ᶠ z in 𝓝[D] x, F z = clip B (t z)) ∨
       (3*B ≤ |t x| ∧ ∀ᶠ z in 𝓝[D] x, ∃ y A J R : ℝ,
         Run A J (t z) y R ∧ A/2+J ≤ B/2 ∧ F z = clip B y)) := by
  intro x hx
  obtain ⟨t,ht,hs,hi,hL⟩ :=
    first_level (b := 3*B) p.compact hx (p.stops x hx) p.continuous
  have ht' := p.finish.2 hi
  have he : ∀ᶠ z in 𝓝[D] x, t ≤ p.stop z :=
    early_stops (b := 3*B) (c := 4*B) p.compact hx p.stops p.continuous ht (by linarith) hs
      (fun z hz hzt => p.exit_value hz (hzt.trans_le ht'))
  refine ⟨fun z => p.m (z,t),at_fixed_time hx p.continuous hi he,?_⟩
  rcases hL with hL | ⟨h₁,h₂⟩
  · right
    refine ⟨hL,?_⟩
    filter_upwards [self_mem_nhdsWithin,he] with z hz htz
    let r := (p.radial z hz t hi htz).some
    exact ⟨_,_,_,_,r.run,r.cost.trans (by linarith only [hB]),p.output z hz⟩
  · have hl : t = p.last := by
      rw [h₁]
      exact le_antisymm (p.finish.2 (p.stops x hx)) (not_lt.mp fun h =>
        (not_lt.mpr (p.exit_value hx h)) (h₂.trans (by linarith)))
    left
    filter_upwards [self_mem_nhdsWithin,he] with z hz htz
    have hh := le_antisymm (p.finish.2 (p.stops z hz)) (hl.symm.trans_le htz)
    have h : p.stop z = t := hh.trans hl.symm
    rw [p.output z hz,h]
    rfl

theorem prefixes {F : ℝ → ℝ} {D : Set ℝ} (s : Sweep B F D)
    (hB : 0 < B) : Prefixes B F D := s.local_prefixes hB

theorem clipped {x : X} (hx : x ∈ D) (hB : 0 < B) (h : |F x| ≤ B) :
    p.stop x = p.last ∧ F x = p.m (x,p.stop x) := by
  have ho : F x = clip B (p.m (x,p.stop x)) := p.output _ hx
  have hf : F x = p.m (x,p.stop x) := by
    rw [ho] at h ⊢
    unfold clip at *
    rcases le_total (p.m (x,p.stop x)) (-2*B) with hl | hl
    · rw [min_eq_right (hl.trans (by linarith)),max_eq_left hl] at h
      linarith only [hB,(abs_le.mp h).1]
    rcases le_total (p.m (x,p.stop x)) (2*B) with hu | hu
    · rw [min_eq_right hu,max_eq_right hl]
    · rw [min_eq_left hu,max_eq_right (by linarith)] at h
      linarith only [hB,(abs_le.mp h).2]
  rw [hf] at h
  exact ⟨le_antisymm (p.finish.2 (p.stops x hx)) (not_lt.mp fun hs =>
    (by linarith only [h,hB,p.exit_value hx hs])),hf⟩

theorem interior {x : X} (hx : x ∈ D) (hB : 0 < B) (h : |F x| ≤ B) :
    ∀ t ∈ p.I, |p.a (x,t)| < 5*B*p.q x := by
  obtain ⟨he,hf⟩ := p.clipped hx hB h
  intro t ht
  have hl : t ≤ p.stop x := (p.finish.2 ht).trans_eq he.symm
  let r := (p.radial x hx t ht hl).some
  have hu : |p.a (x,p.stop x)/p.q x| ≤ 4*B := by
    rw [hf] at h
    exact h.trans (by linarith)
  have he' := r.run.interior hu (by linarith only [r.cost,hB])
  rwa [abs_div,abs_of_pos (p.positive x hx),div_lt_iff₀ (p.positive x hx)] at he'

end Sweep
end Critical.Cap
