import Critical.TransitArcScalarCornerBound

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)


variable (V : Channels Ω) (k l j i : I)



variable (a : RealAxis.HeatSymbol) (t : ℝ)

variable {μ V a t}


open Shield.Alarm.Mass (radiusTime pos)
open Warm (veil shade shade_pos shade_weight veil_pos)
variable {D : ℝ} {x : Column}
local notation "s" => radiusTime t


open Ordered (fourthLimit Fourth fourth_ring)
variable {Y : ℕ → ℝ → Channels Ω} {H g T r : ℝ} {n : ℕ}

def ThirdSpeed (μ : Measure Ω) (a : RealAxis.HeatSymbol) (V : ℝ → Channels Ω)
    (H g T r t : ℝ) (k l j : I) :=
  let Z := veil (radiusTime t) k l j
  let R := speeds μ V t k l j - leading μ (V t) k l j a t
  DifferentiableAt ℝ (fun z => triangle μ (V z) k l j) t ∧
  DifferentiableAt ℝ (fun z => variation μ (V z) k l j) t ∧
  Z * ‖R.1‖ ≤ 384*Stay.traceMass*(radiusTime t*fourthLimit H g (g^4) r t) ∧
  Z * ‖R.2‖ ≤ 384*Stay.traceMass*(radiusTime t*fourthLimit H g (T*g^3) r t)

theorem corner_pair {D E : ℝ} (hd : 0 ≤ D) (he : 0 ≤ E)
    (h : ∀ k l j i, veil (s) k l j * shade (s) i * ‖(corner μ V k l j i).1‖ ≤ (s)^2*D ∧
      veil (s) k l j * shade (s) i * ‖(corner μ V k l j i).2‖ ≤ (s)^2*E)
    (hs : HasSum (fun i => coeff a t i • corners μ V k l j i) x) :
    veil (s) k l j * ‖x.1‖ ≤ 384*Stay.traceMass*(s*D) ∧
    veil (s) k l j * ‖x.2‖ ≤ 384*Stay.traceMass*(s*E) := by
  have hp := corner_bound (μ:=μ) (V:=V) (t:=t) (a:=a) (x:=x) k l j
    (ContinuousLinearMap.fst ℂ ℂ ℂ) hd
  have hq := corner_bound (μ:=μ) (V:=V) (t:=t) (a:=a) (x:=x) k l j
    (ContinuousLinearMap.snd ℂ ℂ ℂ) he
  have h₁ (u : Column) : ContinuousLinearMap.fst ℂ ℂ ℂ u = u.1 := rfl
  have h₂ (u : Column) : ContinuousLinearMap.snd ℂ ℂ ℂ u = u.2 := rfl
  simp only [h₁] at hp
  simp only [h₂] at hq
  exact ⟨hp (fun k l j i => (h k l j i).1) hs,hq (fun k l j i => (h k l j i).2) hs⟩

theorem third_speed [IsProbabilityMeasure μ] (hh : 0 ≤ H) (hg : 0 ≤ g) (ht : 0 ≤ T)
    (h : Balanced μ (Y n t))
    (hc : ∀ k l j i : I, Fourth μ Y ![k,l,j,i] ![l,j,i,k] H g T r n t)
    (hf : Trace a t (fun z => triangle μ (Y n z) k l j)
      (fun i => (cycles μ (Y n t) k l j i).1))
    (hm : Trace a t (fun z => variation μ (Y n z) k l j)
      (fun i => (cycles μ (Y n t) k l j i).2)) :
    ThirdSpeed μ a (Y n) H g T r t k l j := by
  have he := corner_sum k l j h hf hm
  have hb (x : ℝ) (hx : 0 ≤ x) : 0 ≤ fourthLimit H g x r t := by
    unfold fourthLimit Ordered.grow
    positivity
  refine ⟨hf.diff,hm.diff,corner_pair (μ:=μ) (V:=Y n t) (t:=t) (a:=a) k l j
    (hb (g^4) (by positivity)) (hb (T*g^3) (by positivity)) ?_ he⟩
  intro k l j i
  simp only [corner,fourthColumn]
  exact fourth_ring k l j i (hc k l j i)

end Critical.Tangent.Cubic.Feed.Scalar
