import Critical.AlarmMaskTests

/-! Replace the response only at each fixed preceding cut. The
dominated sum is still evaluated on genuine finite mesh entries. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable (x : Series v z) (d : ℕ) (f : EuclideanRealL2)
    (a : TestingScale (windows v z)) (raw : Bool)

structure Moving (h : EuclideanRealL2) extends x.Mobile d a raw where
  strong : Tendsto (fun p => ((x.track p.2).u d f:UnitTorusL2) -
    x.distorted d a raw p (x.R d f)) rareIteratedLimit (𝓝 0)
  potential : ∀ k, Tendsto (x.bulk d f a raw k) rareIteratedLimit
    (𝓝 (∫ y, h y*k.value y*(x.R d f) y))
  defect : ∀ k, Tendsto (x.loss d f a raw k) rareIteratedLimit (𝓝 0)
  bound : ∀ k, ∃ r : ℕ → ℝ, Summable r ∧
    ∀ᶠ p in rareIteratedLimit, ∀ i < p.1, ‖x.cost d f a raw k i p‖ ≤ r i

variable {x d f a raw}

theorem cost_half (x : Series v z) (d : ℕ) (f : EuclideanRealL2)
    (a : TestingScale (windows v z)) (raw : Bool)
    (hr : ∀ n, (v n).p.Origin W φ L B) (b : Sparse W v z)
    (k : RareWeakPDETest) (i : ℕ) (p : ℕ × ℕ) :
    let T := (v p.2).half W (b.regular p.2) (z p.2) (d+i)
    x.cost d f a raw k i p = ⟪T (x.distorted d a raw p k.asLp),
      T (((x.track p.2).u d f):UnitTorusL2)⟫_ℝ := by
  dsimp only
  rw [x.distorted_test,(v p.2).half_pair (b.regular p.2) (hr p.2)]
  rfl

def Moving.localTests (r : x.Moving d f a raw h)
    (hr : ∀ n, (v n).p.Origin W φ L B) (b : Sparse W v z) :
    x.LocalTests d f a raw b h where
  factor := r.toMobile.factors b
  potential := r.potential
  defect := r.defect
  bound := r.bound
  changes := by
    intro k i
    let T (p : ℕ × ℕ) := (v p.2).half W (b.regular p.2) (z p.2) (d+i)
    let g (p : ℕ × ℕ) := ((x.track p.2).u d f:UnitTorusL2) -
      x.distorted d a raw p (x.R d f)
    let y := r.toMobile.factors b
    have hu : Tendsto (fun p => T p (g p)) rareIteratedLimit (𝓝 0) :=
      b.half_zero (d+i) r.strong
    have he := hu.norm.const_mul (y.K/(shrink q*shrink q^(d+i))*‖k.asLp‖)
    rw [norm_zero,mul_zero] at he
    have ht : Tendsto (fun p => ⟪y.V i p k.asLp,T p (g p)⟫_ℝ)
        rareIteratedLimit (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (.of_forall fun _ => norm_nonneg _) ((y.size i).mono fun p hp => ?_) he)
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((y.V i p).le_of_opNorm_le hp _) (norm_nonneg _))
    apply ht.congr
    intro p
    dsimp only [g]
    rw [x.cost_half d f a raw hr b,map_sub,inner_sub_right]
    rfl

theorem Moving.solution (r : x.Moving d f a raw h)
    (hT : TalentiSharpSobolev4) (hr : ∀ n, (v n).p.Origin W φ L B)
    (b : Sparse W v z) (hg : Matrices v)
    {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    Nonempty (Solution h (x.R d f) f hs) :=
  (r.localTests hr b).solution hT hr hg hs ht

end Series
end Critical.Shield.Alarm
