import PaperAlignment.PrefixThermalLevel
import PaperAlignment.PrefixThermalAfter
import PaperAlignment.PrefixLogFaces

/-! Extend the projected inequalities to the final right face after the last insertion. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance thinComplete1Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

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

variable {R C D M Ψ : ℝ}
local notation "n₀" => a.i.length
local notation "t₀" => a.r.logPoint 0



open Force.Mean.LogBound (firstRate)


open OffBall.Source
def ResidualAt_σ (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (ρ : ℝ → ℝ) (endpoints : Bool) :=
  ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ j ≤ a.r.k, (endpoints = true ∨ j < a.r.k) →
      priorSafe a P j → ∀ x ∈ a.r.arc j,
      nearCap a P (rates.height φ β J*a.i.variance) (coupling a.i.strength a.i.ε) j x →
      value_σ a P j x ≤ C*firstRate N ∧
      weight_σ a P j x ≤ D/N*ρ (x-a.r.logPoint 0) + D/N*firstRate N

theorem close_projection_faces_σ (hm : m.Profiles) {ρ : ℝ → ℝ} (hρ : ∀ t, 0 ≤ ρ t)
    (h : ResidualAt_σ W φ m L B J rates ρ false) :
    ResidualAt_σ W φ m L B J rates ρ true := by
  obtain ⟨C,D,hC,hD,h⟩ := h
  refine ⟨C+1,D+1,by positivity,by positivity,?_⟩
  filter_upwards [h,post_mean_log_σ W φ m (L+1) B hm,post_pair_log_σ W φ m (L+1) B hm,
    eventually_ge_atTop (1:ℝ)] with N hp hm' hz hn
  intro a ha hr j hj _ hs x hx hc
  have ht := tiny_pos (zero_lt_one.trans_le hn)
  have hk : ∃ i, i < a.r.k ∧ priorSafe a P i ∧ x ∈ a.r.arc i ∧ i ≤ j ∧
      value_σ a P j x ≤ value_σ a P i x + tiny N^1536 ∧
      weight_σ a P j x ≤ weight_σ a P i x + tiny N^1536 := by
    rcases hj.eq_or_lt with hj|hj
    · subst j
      rw [a.r.last_arc,Set.mem_singleton_iff] at hx
      let i := a.r.k - 1
      have hi : i+1 = a.r.k := Nat.sub_add_cancel hr.steps
      have hi' : i < a.r.k := hi.le
      have hxi : x = a.r.logPoint (i+1) := by rw [hi]; exact hx
      let S : Course (Space Ω) m → Prop := fun _ => True
      let b : Visit (law P : Measure (Space Ω)) S :=
        ⟨a,trivial,i,hi',(a.r.tiles i).label 0,fun j hj => (hs j (hj.trans hi')).safe⟩
      have he : x = OffBall.Source.decision b := by
        rw [hxi,Mesh.logPoint,min_eq_left hi']
        rfl
      refine ⟨i,hi',fun j hj => hs j (hj.trans hi'),hxi.symm ▸ a.r.arc_right i,hi'.le,?_⟩
      rw [he,← hi]
      exact ⟨hm' (v:=b) hr.origin ha (hs i hi').safe,hz (v:=b) hr.origin ha (hs i hi').safe⟩
    exact ⟨j,hj,hs,hx,le_rfl,le_add_of_nonneg_right (by positivity),le_add_of_nonneg_right (by positivity)⟩
  obtain ⟨i,hi,hpi,hxi,hij,hv,hw⟩ := hk
  obtain ⟨h₁,h₂⟩ := hp ha hr i hi.le (.inr hi) hpi x hxi (earlier hc hij hxi le_rfl)
  have hu := zero_lt_one.trans_le hn
  have h₃ : tiny N^1536 ≤ firstRate N :=
    (pow_le_pow_of_le_one ht.le (tiny_small hn) (by decide : (512:ℕ) ≤ 1536)).trans
      ((Mean.LogBound.bare hn 512).trans (Mean.LogBound.first_rate_ge hn))
  have h₄ : tiny N^1536 ≤ N⁻¹*firstRate N :=
    (pow_le_pow_of_le_one ht.le (tiny_small hn) (by decide : (1024:ℕ) ≤ 1536)).trans
      ((Mean.LogBound.bare hn 1024).trans (Mean.LogBound.second_rate hn))
  constructor
  · exact hv.trans ((add_le_add h₁ h₃).trans_eq (by ring))
  · refine hw.trans ((add_le_add h₂ h₄).trans ?_)
    rw [add_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hu.le) (hρ _))
      (by rw [div_eq_mul_inv,div_eq_mul_inv]; exact le_of_eq (by ring))


end MeanPath
end Critical.Shield.Method
