import Critical.AnnulusFreeBills

/-! Enter the row estimate using local field derivatives, unit-volume
directions, a primitive and the noise variables.  No centered product
or scalar mass identity is supplied. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Response
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance annularCostReadyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {E Ω α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n L : ℕ} [NeZero n] [Fintype α]
    {r : Regions UnitTorus μ} {x : UnitTorus} {N θ C R g : ℝ}
    {a : α → Cell n} {b : Response μ n E} {Z : Cell n → Ω → ℝ}
local notation "Q" => allowance N θ
local notation "W" => C*Real.log N/n

def gain (b : Response μ n E) (k i : Cell n) (z : Ω) :=
  b.D (i+k) z (b.basis i)
def coupling (b : Response μ n E) (k i : Cell n) (z : Ω) :=
  b.D (i+k) z (b.primitive i z)

structure Ready (b : Response μ n E) (r : Regions UnitTorus μ) (x : UnitTorus)
    (N θ C R g : ℝ) (a : α → Cell n) (Z : Cell n → Ω → ℝ) where
  re : b.Reach a
  size : (Fintype.card α:ℝ) ≤ allowance N θ
  close : ∀ t, ‖unitScreeningGridCentre n (a t)‖ ≤ C*Real.log N/n
  positive : 0 < g
  slope : g/8 ≤ |b.slope|
  signal : Row r x (C*Real.log N/n) (allowance N θ*R) b.Y
  noise : Row r x (C*Real.log N/n) (allowance N θ) Z
  K : ℝ
  pos : 1 ≤ K
  room : 2*K^2 ≤ allowance N θ
  unit : ∀ i, ‖b.basis i‖ ≤ 1
  derivative : ∀ i, ∀ᵐ z ∂μ, ‖b.D i z‖ ≤ K*g
  primitive : ∀ i, Bill μ (fun z => ‖b.primitive i z‖) (K*R)
  gd : ∀ t i, Measurable (b.gain (a t) i)
  gc : ∀ t i, Measurable (b.coupling (a t) i)
  ld : ∀ t i, Measurable[r.info (closedBall (tile x i) (C*Real.log N/n))] (b.gain (a t) i)
  lc : ∀ t i, Measurable[r.info (closedBall (tile x i) (C*Real.log N/n))]
    (b.coupling (a t) i)

variable (d : b.Ready r x N θ C R g a Z)

theorem Ready.direct (t : α) (i : Cell n) :
    Bill μ (b.gain (a t) i) (d.K*g) := by
  have hh : Bill μ (fun _ => ‖b.basis i‖) 1 :=
    (bill_const _).mono (by rw [abs_of_nonneg (norm_nonneg _)]; exact d.unit _)
  have he := d.positive
  have ht := zero_lt_one.trans_le d.pos
  exact (Bill.pair (D:=fun z => b.D (i+a t) z) (Y:=fun _ => b.basis i)
    (d.gd t i) (by positivity) (d.derivative _) hh).mono (by rw [mul_one])

omit [IsProbabilityMeasure μ] in
theorem Ready.paired (t : α) (i : Cell n) :
    Bill μ (b.coupling (a t) i) (d.K*g*(d.K*R)) := by
  have he := d.positive
  have ht := zero_lt_one.trans_le d.pos
  exact Bill.pair (D:=fun z => b.D (i+a t) z) (Y:=b.primitive i)
    (d.gc t i) (by positivity) (d.derivative _) (d.primitive i)

def Ready.data :
    Localized r α x N θ C R g b.variation n := by
  have hk := zero_lt_one.trans_le d.pos
  have he := d.positive
  have hr : 0 ≤ R := nonneg_of_mul_nonneg_right (d.primitive 0).nn hk
  have h₁ : 2*(d.K*g) ≤ Q*g := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [d.pos,d.room]) he.le
  have h₂ : 2*(d.K*g*(d.K*R)) ≤ Q*(R*g) := by
    rw [show 2*(d.K*g*(d.K*R)) = 2*d.K^2*(R*g) by ring]
    exact mul_le_mul_of_nonneg_right d.room (by positivity)
  refine ⟨b.Y,Z,fun t i z => b.gain (a t) i z - b.mass (a t),
    fun t i z => b.coupling (a t) i z - b.cross (a t),fun t => b.mass (a t),
    fun t => b.cross (a t),b.slope,a,d.close,d.size,d.signal,d.noise,
    fun t => rows_center (b.mass_at (a t)) (d.direct t) h₁ (d.ld t),
    fun t => rows_center (b.cross_at (a t)) (d.paired t) h₂ (d.lc t),
    d.re.mass,d.re.cross,d.slope,?_,?_⟩
  · intro t
    dsimp only
    rw [← b.mass_at (a t) 0]
    exact (d.direct t 0).mean.trans (by linarith only [h₁,(d.direct t 0).nn])
  · intro t
    dsimp only
    rw [← b.cross_at (a t) 0]
    exact (d.paired t 0).mean.trans (by linarith only [h₂,(d.paired t 0).nn])

theorem Ready.reads (hm : 4*L ≤ n) (v : View n N θ) (y : UnitTorus × UnitTorus) :
    FreeSum.reads hm b.Y Z b.basis b.primitive b.D (v.coeff x y) b.slope =ᵐ[μ]
      d.data.read hm v y := by
  have he : ∀ᵐ z ∂μ, ∀ k j : Cell n, k-j ∉ Set.range a →
      b.D k z (b.basis j) = 0 ∧ b.D k z (b.primitive j z) = 0 := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun j => ?_
    by_cases h : k-j ∈ Set.range a
    · exact .of_forall fun z hn => (hn h).elim
    exact ((d.re.direct j k h).and (d.re.paired j k h)).mono fun _ hz _ => hz
  filter_upwards [he] with z hz
  exact reads_eq hm b.Y Z b.basis b.primitive b.D d.re.embedding (v.coeff x y)
    d.data.G d.data.H d.data.d d.data.e z
    (fun k j h => (hz k j h).1) (fun k j h => (hz k j h).2)
    (fun _ _ => (add_sub_cancel _ _).symm) (fun _ _ => (add_sub_cancel _ _).symm)

end Critical.Tangent.FreeSum.Response
