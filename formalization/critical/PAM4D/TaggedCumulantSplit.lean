import PAM4D.RG

/-!
# Exact low-arity slot splits

The third-cumulant equation uses the fifteen partitions of four
variables. The split separates the connected fourth cumulant, the two
singleton contributions and the two binary covariance attachments.
-/

namespace PAM4D

variable {R A : Type*} [CommRing R] [CommRing A]

/-- Fourth cumulant with the moment–cumulant normalization. -/
def fourthCumulant (E : R →+ A) (X Y Z W : R) : A :=
  E (X * Y * Z * W) -
    (E X * E (Y * Z * W) + E Y * E (X * Z * W) + E Z * E (X * Y * W) + E W * E (X * Y * Z)) -
    (E (X * Y) * E (Z * W) + E (X * Z) * E (Y * W) + E (X * W) * E (Y * Z)) +
    2 * (E (X * Y) * E Z * E W + E (X * Z) * E Y * E W + E (X * W) * E Y * E Z +
      E (Y * Z) * E X * E W + E (Y * W) * E X * E Z + E (Z * W) * E X * E Y) -
    6 * E X * E Y * E Z * E W

/-- Product law for a split in the third cumulant. The last two terms
are the two distinct attachments of the other slots to the daughters. -/
theorem thirdCumulant_product (E : R →+ A) (X Y Z W : R) :
    thirdCumulant E (X * Y) Z W =
      fourthCumulant E X Y Z W +
      E X * thirdCumulant E Y Z W + E Y * thirdCumulant E X Z W +
      secondCumulant E X Z * secondCumulant E Y W +
      secondCumulant E X W * secondCumulant E Y Z := by
  unfold fourthCumulant thirdCumulant secondCumulant
  ring

/-- Subtracting the two diagonal covariance attachments leaves exactly
the terms with a complementary covariance in at least one daughter. -/
theorem thirdCumulant_attachment_remainder (E : R →+ A) (X Y Z W : R)
    {xz yw xw yz rxz ryw rxw ryz : A}
    (hXZ : secondCumulant E X Z = xz + rxz)
    (hYW : secondCumulant E Y W = yw + ryw)
    (hXW : secondCumulant E X W = xw + rxw)
    (hYZ : secondCumulant E Y Z = yz + ryz) :
    thirdCumulant E (X * Y) Z W - xz * yw - xw * yz =
      fourthCumulant E X Y Z W +
      E X * thirdCumulant E Y Z W + E Y * thirdCumulant E X Z W +
      (xz * ryw + rxz * yw + rxz * ryw) + (xw * ryz + rxw * yz + rxw * ryz) := by
  rw [thirdCumulant_product, hXZ, hYW, hXW, hYZ]
  ring

end PAM4D
