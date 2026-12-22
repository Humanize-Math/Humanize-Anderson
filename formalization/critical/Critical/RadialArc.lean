import Critical.RadialMoment
import Critical.RadialDrift
import Critical.RadialJump

/-! A common drift coefficient for all the safe pre-decision arcs,
including the arc on which the cap is first reached. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialArcFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}


def raw (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (t : ℝ) :=
  ∫ z, Kernel.constant (courseField a j t) z ∂supply P

theorem height_eq (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (t : ℝ) :
    heightAt a P j t = Real.exp (2*t) * raw a P j t := by
  rw [two_mul,Real.exp_add,← sq]
  rfl

theorem arc_motion :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : Course (Space Ω) m}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {L B : ℝ} {j : ℕ},
      a.Origin W φ L B → MovingProbes m → 2*Real.pi ≤ Real.exp (β/2*a.i.length) →
      j < a.r.k → priorSafe a P j →
      ContinuousOn (raw a P j) (a.r.arc j) ∧
      ∀ t ∈ Ioo (a.r.logPoint j) (a.r.logPoint (j+1)),
        let M := raw a P j
        HasDerivAt M (deriv M t) t ∧
        Real.exp (2*t) * |deriv M t| ≤ C * (loadAt (supply P) (courseField a j t) 2 t +
          (radiusTime t * loadAt (supply P) (courseField a j t) 1 t)^2) := by
  obtain ⟨C,hC,h⟩ := Mean.drift
  refine ⟨C,hC,?_⟩
  intro a W φ L B j ho hm hπ hj hp
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i hi).safe⟩
  let r := full b
  let V := r.field j ∘ r.clipTime j
  let D := r.velocity j ∘ r.clipTime j
  have he : a.r.logPoint j = r.logRadius j := by
    rw [Mesh.logPoint,min_eq_left hj.le]
    rfl
  have hf : a.r.logPoint (j+1) = r.logRadius (j+1) := by
    rw [Mesh.logPoint,min_eq_left hj]
    rfl
  have hv := r.partial_segment ho (le_refl j)
  have hc := hv.constant_mode (supply P)
  have hfield {t} (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      courseField a j t = V t := by
    simp only [V,Function.comp_apply,Track.clipTime,fixTime_same ht]
    exact track_field r ho (le_refl j) ht
  have hh : EqOn (raw a P j) (fun t => ∫ z, Kernel.constant (V t) z ∂supply P)
      (Icc (r.logRadius j) (r.logRadius (j+1))) := by
    intro t ht
    rw [raw,hfield ht]
  rw [Mesh.arc,he,hf]
  refine ⟨hc.1.congr hh,?_⟩
  intro t ht M
  have hs := Ioo_subset_Icc_self ht
  have hd : HasDerivAt M (∫ z, Kernel.constant (D t) z ∂supply P) t :=
    (hc.2 _ ht).congr_of_eventuallyEq (by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hst
      exact hh hst)
  obtain ⟨G,hG,_,ha⟩ := ho.reference j
  obtain ⟨hu,hπ'⟩ := r.small_radii ho hπ (le_refl j) hs
  have hr : Mean.Regular (supply P) (V t) (D t) a.a t := by
    simp only [V,D,Function.comp_apply,Track.clipTime,fixTime_same hs]
    exact r.mean_regular ho hm (le_refl j) hs
  rw [hd.deriv,hfield hs,two_mul,Real.exp_add,← sq]
  exact ⟨hd,h hG ha hu hπ' hr (hv.change.limit t 1)⟩

end MeanPath
end Critical.Shield.Method
