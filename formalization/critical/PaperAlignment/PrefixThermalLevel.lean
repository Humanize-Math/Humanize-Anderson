import PaperAlignment.PrefixThermalScalar
import PaperAlignment.PrefixLogGronwall

/-! The scalar level is independent of smoothing, while the two remainders retain the prescribed width. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance thinPriceFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 980000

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

variable [ζ₀ : PrefixWidth]
variable {i j : ℕ} {x y A g : ℝ}

variable {R C D M Ψ : ℝ}
local notation "n₀" => a.i.length
local notation "t₀" => a.r.logPoint 0



open Force.Mean.LogBound (firstRate)

def value_σ (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x : ℝ) :=
  Mean.price_σ (supply P) (courseField a j x) x

def level_σ (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x : ℝ) :=
  Mean.baseline_σ (supply P) (courseField a j x) x

def weight_σ (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x : ℝ) :=
  Mean.pairCost_σ (supply P) (courseField a j x) x

def scores_σ (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x R : ℝ) :=
  {z : ℝ | ∃ i y, Before a j x i y ∧
    z = value_σ a P i y / growth a.i.length R (a.r.logPoint 0) y}

theorem mem_scores_σ (P : ProbabilityMeasure Ω) (R : ℝ) (h : Before a j x i y) :
    value_σ a P i y / growth n₀ R t₀ y ∈ scores_σ a P j x R := ⟨i,y,h,rfl⟩

theorem value_nonneg_σ (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x : ℝ) :
    0 ≤ value_σ a P j x := Mean.price_nonneg_σ ..

def envelope_σ (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x R : ℝ) :=
  sSup (scores_σ a P j x R)

theorem level_same (hr : AdmissibleRecord W φ q m L B J a) (hv : MovingProbes m)
    (hj : j < a.r.k) (hp : priorSafe a P j) (hx : x ∈ a.r.arc j) :
    level_σ a P j x = level a P j x := by
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i hi).safe⟩
  have ht := full_arc (b := b) le_rfl hx
  have hreg := (full b).mean_regular hr.origin hv le_rfl ht
  have he : courseField a j x = (full b).field j x := track_field (full b) hr.origin le_rfl ht
  rw [level_σ,level,he]
  exact Mean.baseline_σ_eq (supply P) hreg.input

theorem squeeze_σ (hx : x ∈ a.r.arc j) {v : ℝ}
    (h : ∀ i y, Before a j x i y →
      value_σ a P i y / growth n₀ R t₀ y ≤ v + envelope_σ a P j x R / 2) :
    envelope_σ a P j x R ≤ 2*v := by
  have he : envelope_σ a P j x R ≤ v + envelope_σ a P j x R / 2 := by
    apply csSup_le ⟨_,mem_scores_σ P R (.refl hx)⟩
    rintro z ⟨i,y,hy,rfl⟩
    exact h i y hy
  linarith

end MeanPath
end Critical.Shield.Method
