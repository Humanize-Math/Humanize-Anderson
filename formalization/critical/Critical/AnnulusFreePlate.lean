import Critical.AnnulusFreeGlide

/-! One finite neighbourhood of each lattice centre supplies both the mean response and each profile increment. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Response
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass Classical
local instance whirlPlateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlPlateVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {E Ω α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n L : ℕ} [NeZero n] [Fintype α]
    {r : Regions UnitTorus μ} {x : UnitTorus} {N θ C R g d₀ ℓ K : ℝ}
    {a : α → Cell n} {b : Response μ n E} {Z : Cell n → Ω → ℝ}
    {d : b.Ready r x N θ C R g a Z} {hm : 4*L ≤ n}
local notation "Q" => allowance N θ
local notation "W" => C*Real.log N/n
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "U" => patch (1/(n:ℝ)) ℓ 0
local notation "λ₀" => Measure.real (π₀) (U)

structure Base (b : Response μ n E) (r : Regions UnitTorus μ) (x : UnitTorus)
    (N θ C g K : ℝ) (a : α → Cell n) where
  re : b.Reach a
  size : (Fintype.card α:ℝ) ≤ allowance N θ
  close : ∀ t, ‖unitScreeningGridCentre n (a t)‖ ≤ C*Real.log N/n
  positive : 0 < g
  derivative : ∀ i, ∀ᵐ z ∂μ, ‖b.D i z‖ ≤ K*g
  gd : ∀ t i, Measurable (b.gain (a t) i)
  gc : ∀ t i, Measurable (b.coupling (a t) i)
  ld : ∀ t i, Measurable[r.info (closedBall (tile x i) (C*Real.log N/n))] (b.gain (a t) i)
  lc : ∀ t i, Measurable[r.info (closedBall (tile x i) (C*Real.log N/n))]
    (b.coupling (a t) i)

structure Supplied (b : Response μ n E) (r : Regions UnitTorus μ) (x : UnitTorus)
    (N θ C R K : ℝ) (Z : Cell n → Ω → ℝ) : Prop where
  signal : Row r x (C*Real.log N/n) (allowance N θ*R) b.Y
  noise : Row r x (C*Real.log N/n) (allowance N θ) Z
  pos : 1 ≤ K
  room : 2*K^2 ≤ allowance N θ
  unit : ∀ i, ‖b.basis i‖ ≤ 1
  primitive : ∀ i, Bill μ (fun z => ‖b.primitive i z‖) (K*R)

def Base.prepare (d₁ : b.Base r x N θ C g K a) (d₂ : b.Supplied r x N θ C R K Z) (hl : g/8 ≤ |b.slope|) :
    b.Ready r x N θ C R g a Z :=
  ⟨d₁.re,d₁.size,d₁.close,d₁.positive,hl,d₂.signal,d₂.noise,K,
   d₂.pos,d₂.room,d₂.unit,d₁.derivative,d₂.primitive,d₁.gd,d₁.gc,d₁.ld,d₁.lc⟩

structure Sensing (_d₁ : b.Base r x N θ C g K a) (A : Cell n → Ω → E →L[ℝ] ℝ) : Prop where
  off : ∀ z i j, j-i ∉ Set.range a → A j z (b.basis i) = 0 ∧ A j z (b.primitive i z) = 0
  deriv : ∀ k, ∀ᵐ z ∂μ, ‖A k z‖ ≤ K*g
  md : ∀ t i, Measurable (fun z => A (i+a t) z (b.basis i))
  mc : ∀ t i, Measurable (fun z => A (i+a t) z (b.primitive i z))
  ld : ∀ t i, Measurable[r.info (closedBall (tile x i) (C*Real.log N/n))]
    (fun z => A (i+a t) z (b.basis i))
  lc : ∀ t i, Measurable[r.info (closedBall (tile x i) (C*Real.log N/n))]
    (fun z => A (i+a t) z (b.primitive i z))

def Base.side {A : Cell n → Ω → E →L[ℝ] ℝ} (d₁ : b.Base r x N θ C g K a)
    (d₂ : b.Supplied r x N θ C R K Z) (hl : g/8 ≤ |b.slope|) (p : Sensing d₁ A) :
    Side (d₁.prepare d₂ hl) A := by
  let I (k : Cell n) := Finset.univ.image (fun t => k-a t)
  have he (k i : Cell n) : i ∈ I k ↔ ∃ t, k = i+a t := by
    simp only [I,Finset.mem_image,Finset.mem_univ,true_and,sub_eq_iff_eq_add]
  refine ⟨I,?_,?_,?_,p.deriv,?_,?_,?_,?_⟩
  · intro k
    exact (Nat.cast_le.mpr (Finset.card_image_le.trans (le_of_eq (Finset.card_univ)))).trans d₁.size
  · intro k i hi
    obtain ⟨t,rfl⟩ := (he _ _).mp hi
    rw [tile,tile,grid_add, ← add_assoc, dist_eq_norm,sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg]
    exact d₁.close t
  · intro z k i hi
    refine p.off z i k ?_
    rintro ⟨t,ht⟩
    exact hi ((he _ _).mpr ⟨t, by rw [ht]; abel⟩)
  · intro k i hi; obtain ⟨t,rfl⟩ := (he _ _).mp hi; exact p.md _ _
  · intro k i hi; obtain ⟨t,rfl⟩ := (he _ _).mp hi; exact p.mc _ _
  · intro k i hi; obtain ⟨t,rfl⟩ := (he _ _).mp hi; exact p.ld _ _
  · intro k i hi; obtain ⟨t,rfl⟩ := (he _ _).mp hi; exact p.lc _ _

end Critical.Tangent.FreeSum.Response
