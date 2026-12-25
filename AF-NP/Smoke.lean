import TableCheck

/-! A small executable check of the certificate checker on raw lists. -/
namespace Reduction

-- A nontrivial inverse pair and five ways to fail the raw checks.
#guard verifyRows [2,0,1] [1,2,0] [2,0,1]
#guard !verifyRows [2,0,1] [1,2,0] [1,2,0]
#guard !verifyRows [2,0,1] [1,2] [2,0,1]
#guard !verifyRows [2,0,1] [1,2,3] [2,0,1]
#guard !verifyRows [2,0,0] [1,2,0] [2,0,1]
#guard !verifyRows [] [] []

end Reduction
