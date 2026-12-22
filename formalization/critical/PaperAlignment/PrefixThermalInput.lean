import PaperAlignment.PrefixThermalLevel
import PaperAlignment.PrefixThermalCoupled
import PaperAlignment.PrefixThermalMotion
import PaperAlignment.PrefixThermalLogPath
import PaperAlignment.PrefixThermalFirst
import PaperAlignment.PrefixThermalReflection
import PaperAlignment.PrefixEvenInput

/-! Second cumulant with the quadratic transient. Only the zero mode uses the original heat scale. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance thinInput1Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
  {rates : Contact.Rates} {e : ThermalRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


open OffBall.Source.Boot Force.Mean Force.Mean.PairPath
local notation "μ₀" => (law P : Measure (Space Ω))

namespace MeanPath


def EvenPairInput_σ (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (i : ℕ) (t D : ℝ) : Prop :=
  ∀ U : ℝ, 0 ≤ U → (∀ l ≤ i, ∀ s ∈ a.r.arc l, s ≤ t → value_σ a P l s ≤ U) →
    weight_σ a P i t ≤ D/a.i.length*Real.exp (-(t-a.r.logPoint 0))^2 +
      D*LogBound.budget a.i.length 1024 + D/a.i.length*U


theorem even_pair_input_σ (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) (he : e.z ≤ 1)
    (hseed : ∀ {s : Course (Space Ω) m → Prop} (b : Visit (law P : Measure (Space Ω)) s),
      b.p.Origin W φ (L+1) B → (full b).SeedEven_σ)
    {C' : ℝ} (hc : 0 ≤ C') :
    ∃ K D : ℝ, 0 < K ∧ 0 ≤ D ∧ ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ i < a.r.k, ∀ t ∈ a.r.arc i,
      priorSafe a P i → MeanUpTo_σ a P i t K e →
      (∀ l ≤ i, ∀ s ∈ a.r.arc l, s ≤ t → level_σ a P l s ≤ C'/a.i.length) →
        EvenPairInput_σ a P i t D := by
  obtain ⟨A,hA,hstart⟩ := start_prices_σ W φ m L J hm hb
  obtain ⟨K,hK,hpair⟩ := local_pair W φ m L J hm hmv hb
  obtain ⟨M,hM,h₁⟩ := hpair e.internal e.low
  obtain ⟨R,_,h₂⟩ := Track.path_prices_σ W φ m (L+1) B hm e.strength e.top he e.rate
    (le_refl 2) (by decide) (by decide : 760+2 ≤ 255*(2+1)) coarseCovarianceOrder
  obtain ⟨S,_,h₃⟩ := Track.log_path_σ W φ m (L+1) B hm e.strength e.top he e.rate
  obtain ⟨D,hD,hw⟩ := Track.even_window_σ W φ m (L+1) B hmv hA
    (by positivity : 0 ≤ K*(2*Real.pi)^2) hc
  refine ⟨max M (max R S),D,lt_max_of_lt_left hM,hD,?_⟩
  have hexp := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  filter_upwards [log_triple_start_σ W φ m L J hm hb,hstart,h₁,h₂,h₃,eventually_ge_atTop (1:ℝ),
    hexp.eventually (eventually_ge_atTop (2*Real.pi))] with N htri h₀ h₁ h₂ h₃ hn hπ
  intro a ha hr j hj t ht hp hl hbase U hu hmean
  subst N
  let V : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) V :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i hi).safe⟩
  have hx := full_arc (b := b) le_rfl ht
  have he : courseField a j t = (full b).field j t := track_field (full b) hr.origin le_rfl hx
  have ho : a.r.logPoint 0 = (full b).logRadius 0 := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    rfl
  have hm' := hl.mono (le_max_right M (max R S))
  have he₃ := htri (b := b) hr rfl
  obtain ⟨he₂,_⟩ := h₀ (b := b) hr rfl
  obtain ⟨hs₂,hi₂⟩ := h₂ (full b) hr.origin rfl t hx.1 (MeanUpTo_σ.advance (b := b)
    hr.origin (hm'.mono (le_max_left R S)))
  obtain ⟨hs₃,hi₃⟩ := h₃ (full b) hr.origin rfl t hx.1 (MeanUpTo_σ.advance (b := b)
    hr.origin (hm'.mono (le_max_right R S)))
  rw [weight_σ,he,ho]
  refine hw (full b) hr.origin hn hπ t hx ⟨he₂,he₃,hs₂,hi₂,hs₃,hi₃⟩ (hseed b hr.origin) U hu ?_
  intro i hi s hs hst
  have hs' := scan_arc (b := b) hi hs
  have hw : courseField a i s = (full b).field i s := track_field (full b) hr.origin hi hs
  have hload := h₁ a rfl hr i (le_trans hi hj.le) s hs'
    (fun l hl => hp l (hl.trans_le hi))
    (restrict (hl.base.mono (le_max_left M (max R S))) hi hst)
  have hg : 0 < coupling a.i.strength a.i.ε :=
    div_pos a.i.coupling_pos (Real.sqrt_pos.mpr a.i.length_pos)
  have hprice := pow_le_pow_left₀ hg.le (corridor_tiny hr.corridor) 2
  rw [mul_pow,← pow_mul,show (256*2:ℕ) = 512 from rfl,tiny_512 a.i.length_pos] at hprice
  rw [← hw]
  refine ⟨hmean i hi s hs' hst,hbase i hi s hs' hst,?_⟩
  exact hload.trans ((mul_le_mul_of_nonneg_left hprice hK.le).trans_eq
    (by rw [← mul_assoc,← div_eq_mul_inv]))

end MeanPath

end Critical.Shield.Method
